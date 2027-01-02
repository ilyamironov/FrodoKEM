import BitEncoding

/-! Read the serialized private oracle addresses as their actual IETF fields.
The delimiter is the last set bit of a padded address, even when the final
data field is all zero or the salt is empty. No address table is used. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Assembly Fetch RewindAmplify Figure5LimitedEncoding
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private PrivateCoins.short from FiniteCoins
open private Figure5QuantumCPA.shapes from SecurityProofs.Quantum.Figure5.QuantumXOF
variable {p : Profile}

def readKey (p : Profile) (bs : List Bool) : Option (Pub p) :=
  (Figure5Wire.decodeField p.pkBytes bs).map fun r =>
    AlgebraicIetf.publicOf p (Ietf.parsePublic p r)

theorem readKey_key (v : Pub p) : readKey p (key v) = some v := by
  change Option.map _ (Figure5Wire.decodeField p.pkBytes
    (Figure5Wire.field (Ietf.publicBytes (AlgebraicIetf.publicTo p v)))) = _
  simp

abbrev bodyBytes (p : Profile) := p.packedBytes 8 p.n + p.packedBytes 8 8

def readBody (p : Profile) (bs : List Bool) : Option (Body p) :=
  (Figure5Wire.decodeField (bodyBytes p) bs).map fun r =>
    let z := Ietf.splitAt (n:=p.packedBytes 8 p.n) (m:=p.packedBytes 8 8) r
    AlgebraicIetf.bodyOf p ⟨z.1,z.2⟩

theorem readBody_body (v : Body p) :
    readBody p ((Figure5Profile.wire p).ct v) = some v := by
  let z := AlgebraicIetf.bodyTo p v
  unfold readBody
  change Option.map _ (Figure5Wire.decodeField _ (Figure5Wire.field (z.c1.append z.c2))) = _
  simp [z]
  exact AlgebraicIetf.bodyOf_bodyTo p v

def divide (n : ℕ) (bs : List Bool) := (bs.take n,bs.drop n)

theorem divide_eq {n : ℕ} {xs : List Bool} (h : xs.length = n) (ys : List Bool) :
    divide n (xs ++ ys) = (xs,ys) := by subst n; simp [divide]

def readDerive (p : Profile) (bs : List Bool) : Option (Derive p) := do
  let a := divide (8*p.secBytes) bs
  let b := divide (8*p.secBytes) a.2
  return (← Figure5Wire.decodeField _ a.1, ← Figure5Wire.decodeField _ b.1,
    ← Figure5Wire.decodeField _ b.2)

def readFinal (p : Profile) (bs : List Bool) : Option (Final p) := do
  let a := divide (8*bodyBytes p) bs
  let b := divide (8*p.saltBytes) a.2
  return (← readBody p a.1, ← Figure5Wire.decodeField _ b.1, ← Figure5Wire.decodeField _ b.2)

def readAddr (p : Profile) (bs : List Bool) : Option (Figure5QuantumCPA.Addr p) :=
  if bs.length < keyWidth p then (readDerive p bs).map (fun v => .inr (.inl v))
  else if bs.length = keyWidth p then (readKey p bs).map Sum.inl
  else (readFinal p bs).map (fun v => .inr (.inr v))

theorem readAddr_ok (v : Figure5QuantumCPA.Addr p) :
    readAddr p (serialized p v) = some v := by
  rcases v with v | ⟨d,m,s⟩ | ⟨c,s,k⟩
  · change readAddr p (key v) = _
    simp [readAddr,readKey_key,key_length]
  · change readAddr p (Figure5Wire.field d ++ Figure5Wire.field m ++ Figure5Wire.field s) = _
    have h := (Figure5QuantumCPA.shapes p).1
    simp only [readAddr,List.length_append,Figure5Wire.field_length,keyWidth,ite_eq_left h]
    rw [List.append_assoc]
    simp [readDerive,divide_eq (Figure5Wire.field_length d),divide_eq (Figure5Wire.field_length m)]
  · let body := (Figure5Profile.wire p).ct c
    have len : body.length = 8 * bodyBytes p := Figure5Wire.field_length _
    change readAddr p (body ++ Figure5Wire.field s ++ Figure5Wire.field k) = _
    have h : keyWidth p < 8 * bodyBytes p + 8*p.saltBytes + 8*p.secBytes := (Figure5QuantumCPA.shapes p).2
    simp only [readAddr,List.length_append,len,Figure5Wire.field_length,ite_eq_right (not_lt.mpr h.le),
      ite_eq_right (Ne.symm h.ne)]
    have eq : readBody p body = some c := readBody_body _
    rw [List.append_assoc]
    simp [readFinal,divide_eq len,divide_eq (Figure5Wire.field_length s),eq]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
