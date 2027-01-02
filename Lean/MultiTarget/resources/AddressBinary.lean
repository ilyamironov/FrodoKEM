import AddressWireOps
import BitParser
import QAssembler

/-! A binary stream for the extended instruction set. Legacy operations
use the existing token decoder. Bus numbers and wire positions are unary.
All recursion uses a list tail or a bit-length fuel. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Frodo.Security Figure5LimitedEncoding
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 580000
set_option warn.classDefReducibility false
variable {p : Profile} {w : ℕ}

def natBits (n : ℕ) := List.replicate n true ++ [false]

def readNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: tail => some (0,tail)
  | true :: tail => (readNat tail).map fun e => (e.1+1,e.2)

@[simp] theorem readNat_ok (n : ℕ) (tail : List Bool) :
    readNat (natBits n ++ tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readNat (true :: (natBits n ++ tail)) = _
    rw [readNat,ih]
    rfl

def pinBits : Pin p → List Bool
  | .inl j => false :: natBits j.val
  | .inr j => true :: natBits j.val

def readPin (p : Profile) : List Bool → Option (Pin p × List Bool)
  | [] => none
  | false :: tail => do
    let (n,r) ← readNat tail
    if h : n < keyBits p then some (.inl ⟨n,h⟩, r) else none
  | true :: tail => do
    let (n,r) ← readNat tail
    if h : n < bits p then some (.inr ⟨n,h⟩, r) else none

@[simp] theorem readPin_ok (j : Pin p) (tail : List Bool) :
    readPin p (pinBits j ++ tail) = some (j,tail) := by
  cases j <;> simp [pinBits,readPin]

def old (g : Op p (w+1)) := MatrixOracle.Demand.Binary.encode (Assembler.instruction g)

def recover (p : Profile) (w : ℕ) (bs : List Bool) : Option (Op p (w+1)) := do
  let xs ← MatrixOracle.Demand.Binary.scan p bs.length bs
  (xs.foldl Reader.step ({} : Reader p w)).boot.head?

theorem recover_ok (g : Op p (w+1)) : recover p w (old g) = some g := by
  unfold recover old
  rw [MatrixOracle.Demand.Binary.scan_encoded _
    _ (MatrixOracle.Demand.Binary.enough _ le_rfl)]
  change ((Assembler.instruction g).foldl Reader.step ({} : Reader p w)).boot.head? = _
  rw [Assembler.read_instruction]
  rfl

def line : Instr p (w+1) → List Bool
  | .queryT => [false,false]
  | .queryH => [false,true]
  | .legacy g => [true,false] ++ natBits (old g).length ++ old g
  | .write i j => [true,true,false] ++ pinBits j ++ natBits i.val
  | .read j i => [true,true,true] ++ pinBits j ++ natBits i.val

def next (p : Profile) (w : ℕ) : List Bool → Option (Instr p (w+1) × List Bool)
  | false :: false :: r => some (.queryT,r)
  | false :: true :: r => some (.queryH,r)
  | true :: false :: r => do
    let (n,t) ← readNat r
    let g ← recover p w (t.take n)
    return (.legacy g,t.drop n)
  | true :: true :: b :: r => do
    let (j,t) ← readPin p r
    let (n,u) ← readNat t
    if h : n < w+1 then some ((if b then .read j ⟨n,h⟩ else .write ⟨n,h⟩ j),u) else none
  | _ => none

theorem next_ok (g : Instr p (w+1)) (r : List Bool) :
    next p w (line g ++ r) = some (g,r) := by
  cases g with
  | queryT | queryH => rfl
  | legacy g =>
    change next p w (true :: false :: ((natBits (old g).length ++ old g) ++ r)) = _
    rw [List.append_assoc]
    simp [next,recover_ok]
  | write i j =>
    change next p w (true :: true :: false :: ((pinBits j ++ natBits i.val) ++ r)) = _
    rw [List.append_assoc]
    simp [next,Nat.le_of_lt_succ i.isLt]
  | read j i =>
    change next p w (true :: true :: true :: ((pinBits j ++ natBits i.val) ++ r)) = _
    rw [List.append_assoc]
    simp [next,Nat.le_of_lt_succ i.isLt]

def encode (xs : List (Instr p (w+1))) := xs.flatMap line

def loop (p : Profile) (w : ℕ) : ℕ → List Bool → Option (List (Instr p (w+1)))
  | 0, bs => if bs.isEmpty then some [] else none
  | k+1, bs => if bs.isEmpty then some [] else do
    let (g,r) ← next p w bs
    let tail ← loop p w k r
    return g::tail

def parse (p : Profile) (w : ℕ) (bs : List Bool) := loop p w bs.length bs

theorem line_pos (g : Instr p (w+1)) : 0 < (line g).length := by
  cases g <;> simp [line]

theorem loop_ok (xs : List (Instr p (w+1))) (k : ℕ) (hk : (encode xs).length ≤ k) :
    loop p w k (encode xs) = some xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons g gs ih =>
    have hp := line_pos g
    have eq : encode (g::gs) = line g ++ encode gs := List.flatMap_cons
    rw [eq,List.length_append] at hk
    have empty : (line g ++ encode gs).isEmpty = false := by
      simp only [List.isEmpty_eq_false_iff]
      intro e
      have h := congrArg List.length e
      rw [List.length_append,List.length_nil] at h
      omega
    cases k with
    | zero => omega
    | succ k =>
      rw [eq,loop,empty,ite_eq_right (by decide),next_ok]
      simp [ih k (by omega)]

@[simp] theorem parse_encode (xs : List (Instr p (w+1))) :
    parse p w (encode xs) = some xs :=
  loop_ok xs _ le_rfl

theorem encode_append (xs ys : List (Instr p (w+1))) :
    encode (xs ++ ys) = encode xs ++ encode ys := List.flatMap_append

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
