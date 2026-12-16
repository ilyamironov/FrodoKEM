import CRef_to_Lean.Concrete

/-! FrodoKEM-640-SHAKE, NIST response file, count 0. The two fixed
random tapes are the DRBG output for the seed checked below. Compare
the actual bytes with the checked-in response, including the secret key.
This is an executable regression test, independent of the Lean proofs. -/
open Frodo

namespace KatCheck

private def nibble (c : Char) : IO Nat := do
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then return n-48
  if 65 ≤ n && n ≤ 70 then return n-55
  throw <| IO.userError "Invalid hexadecimal digit"

private def bytes (s : String) : IO (Array UInt8) := do
  let mut out := #[]
  let mut high := none
  for c in s.toList do
    let n ← nibble c
    match high with
    | none => high := some n
    | some k =>
      out := out.push (UInt8.ofNat (16*k+n))
      high := none
  if high.isSome then throw <| IO.userError "Odd hex length"
  return out

private def check (field : String) (x : Array UInt8) (line : String) : IO Unit := do
  let [k,v] := line.splitOn " = " | throw <| IO.userError s!"Missing {field}"
  unless k == field && x == (← bytes v) do throw <| IO.userError s!"Mismatch in {field}"

private def block (n : Nat) (a : Array UInt8) (i : Nat) : KEM.Bytes n :=
  Vector.ofFn fun j => a[i+j.val]!

def test : IO Unit := do
  let path := "../../FrodoKEM/KAT/PQCkemKAT_19888_shake.rsp"
  let lines ← IO.FS.lines path
  unless lines[0]! == "# FrodoKEM-640-SHAKE" && lines[2]! == "count = 0" do
    throw <| IO.userError "Wrong KAT profile or count"
  check "seed" (← bytes "061550234D158C5EC95595FE04EF7A25767F2E24CC2BC479D09D86DC9ABCFDE7056A8C266F9EF97ED08541DBD2E1FFA1") lines[3]!
  let kc ← bytes "7C9935A0B07694AA0C6D10E4DB6B1ADD2FD81A25CCB148032DCD739936737F2DB505D7CFAD1B497499323C8686325E4792F267AAFA3F87CA60D01CB54F29202A"
  let ec ← bytes "EB4A7C66EF4EBA2DDB38C88D8BC706B1D639002198172A7B1942ECA8F6C001BA26202BEE59AC275484EA767D41D8D357"
  let p : KEM.Profile := ⟨.l640, .standard, .shake⟩
  let key : KEM.KeyCoins p := ⟨block _ kc 0, block _ kc 16, block _ kc 48⟩
  let enc : KEM.EncCoins p := ⟨block _ ec 0, block _ ec 16⟩
  let (pk,sk) := KEM.keygenBytes p KEM.fipsPrimitives key
  check "pk" pk.toArray lines[4]!
  check "sk" sk.toArray lines[5]!
  let (ct,ss) := KEM.encapsBytes p KEM.fipsPrimitives pk enc
  check "ct" ct.toArray lines[6]!
  check "ss" ss.toArray lines[7]!
  check "ss" (KEM.decapsBytes p KEM.fipsPrimitives sk ct).toArray lines[7]!
  IO.println "FrodoKEM-640-SHAKE KAT 0 passed for pk, sk, ct, ss and decapsulation."

end KatCheck

def main := KatCheck.test
