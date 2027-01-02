import WidePortHeld
import BitRecordSelect
import PackedShadowTags

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed Physical.Suffix

abbrev addr (p : Profile) := bits p
abbrev key (p : Profile) := addressWidth p
abbrev s (p : Profile) := Source.Translate.spill p
abbrev f (p : Profile) := p.secBytes*8

def active (p : Profile) (x : Bits (addr p)) :=
  !(x (Shadow.pkPos p) || x (Shadow.lastPos p))

theorem active_ok (x : Figure5QuantumCPA.Addr p) :
    active p (privateAddr p x) = Measured.enabled x := by
  let r : Register p 0 := (((initial p 0).1.1,x,fun _ => false),fun _ => false)
  have h := congrArg Prod.fst (Shadow.tags (u:=0) r (fun _ => false))
  change (binary p 0 r (Shadow.address p 0 (Shadow.pkPos p)) ||
    binary p 0 r (Shadow.address p 0 (Shadow.lastPos p))) = (Shadow.flags x).1 at h
  rw [Shadow.address_ok,Shadow.address_ok] at h
  change (privateAddr p x _ || privateAddr p x _) = _ at h
  rw [active,h]
  rcases x with z | (z | z) <;> rfl

def offKey (p : Profile) : Derive p :=
  (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0)

def src (p : Profile) (i : Fin (key p)) : Fin (addr p) :=
  ⟨i.val,by
    have h := i.isLt
    unfold key addressWidth at h
    unfold addr bits Figure5LimitedEncoding.extra
    omega⟩

theorem prefix_ok (v : Derive p) (i : Fin (key p)) :
    privateAddr p (Measured.tag p v) (src p i) = Physical.address p v i := by
  rcases v with ⟨d,m,r⟩
  change Figure5LimitedEncoding.pad
    (Figure5Wire.field d ++ Figure5Wire.field m ++ Figure5Wire.field r) i.val =
      concat (bytes _ d,concat (bytes _ m,bytes _ r)) i
  have small : i.val < (Figure5Wire.field d ++ Figure5Wire.field m ++ Figure5Wire.field r).length := by
    simp only [List.length_append,Figure5Wire.field_length]
    have h := i.isLt
    unfold key addressWidth at h
    omega
  rw [List.append_assoc] at small ⊢
  rw [Figure5LimitedEncoding.pad,dite_eq_left small]
  obtain ⟨i|i,rfl⟩ := (@finSumFinEquiv (8*p.secBytes) (8*p.secBytes + 8*p.saltBytes)).surjective i
  · change _ = concat _ (Fin.castAdd _ i)
    rw [low,List.getElem_append_left (by simp)]
    rfl
  · change _ = concat _ (Fin.natAdd _ i)
    rw [high,List.getElem_append_right (by simp)]
    simp
    obtain ⟨i|i,rfl⟩ := (@finSumFinEquiv (8*p.secBytes) (8*p.saltBytes)).surjective i
    · change _ = concat _ (Fin.castAdd _ i)
      rw [low,List.getElem_append_left (by simp)]
      rfl
    · change _ = concat _ (Fin.natAdd _ i)
      rw [high,List.getElem_append_right (by simp)]
      simp
      rfl

/-- Two tests of the length delimiters and one controlled bit per output. -/
def material (p : Profile) (x : Bits (addr p)) (i : Fin (key p)) : Bool :=
  let v := Physical.address p (offKey p) i
  v ^^ (active p x && (x (src p i) ^^ v))

theorem material_ok [LinearOrder (Derive p)] (cx : Address (Derive p) (key p))
    (hc : BitRecord.Select.Aligned cx) (y : Source.Wires p w) :
    material p (privateAddr p (y.1 0)) =
      NormalForm.BitCircuit.wires (cx.encode (Measured.stage y).1) := by
  let pick := fun z : Figure5QuantumCPA.Addr p => (match z with
    | .inr (.inl v) => some v
    | _ => none).getD (offKey p)
  funext i
  change _ = (cx.encode (pick (y.1 0))).getLsbD i
  rw [hc,material,active_ok]
  rcases y.1 0 with z | (z | z)
  · simp [Measured.enabled,pick]
  · rw [show privateAddr p (.inr (.inl z)) (src p i) = _ from prefix_ok z i]
    simp [Measured.enabled,pick]
    cases Physical.address p (offKey p) i <;> simp
  · simp [Measured.enabled,pick]

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
