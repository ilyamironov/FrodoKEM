import StageWiring

/-! Exact read addresses in the public joint frame. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Hardware Physical.Suffix Routed.Joint QuantumSparseStorage.SlotGates
variable {A : Type} [Fintype A] [Rank A] (le : Fintype.card (Header p) + Fintype.card A ≤ k)
  (h : Tape p) (T : Table p) (hn : n ≤ 2*q) (x : Physical.Label p w n)

abbrev blank (p : Profile) := Classical.arbitrary (Field p)
abbrev empty (p : Profile) (w : ℕ) := Physical.emptyEntry p w

def bitsOn : Bus p w (2*q) A → Bool
  | .inl i => Fetch.saved (MatrixOracle.index p) h T i
  | .inr (.inl i) => (Control.visible _ _ n x).2.1.2.2.2 i
  | .inr (.inr (.inl _)) => decide ((Control.visible _ _ n x).1 ≠ blank p)
  | .inr (.inr (.inr (.inl i))) => Physical.records (empty p w) (2*q) x i
  | .inr (.inr (.inr (.inr _))) => false

theorem pos_read (i : Bus p w (2*q) A) :
    ((frame h T w q k hn).label x).2 (pos le w q i) = bitsOn h T x i := by
  change (Detect.extend (Fetch.view p (MatrixOracle.slots p) (innerWidth p w q k)
    (Fetch.saved (MatrixOracle.index p) h T, Physical.label (Physical.canonical p)
      (2*(q+q)+Fintype.card (Derive p)) (2*q) k (blank p) (empty p w) x))).2 _ = _
  rcases i with i|i|i|i|i <;>
    simp only [bitsOn,pos,base,down_eq,up_eq,two_left,two_right,Function.Embedding.refl_apply,
      Detect.extend,append,Fetch.view,Equiv.coe_fn_mk,Physical.label,Physical.extras,low,high]
  simp only [Source.Translate.reorder,Equiv.trans_apply,Source.Translate.extend,
    Source.view,Equiv.coe_fn_mk,high]

theorem output_zero :
    ((frame h T w q k hn).label x).2 (Routed.Joint.output p (innerWidth p w q k)) = false := by
  change (Detect.extend (Fetch.view p (MatrixOracle.slots p) (innerWidth p w q k)
    (Fetch.saved (MatrixOracle.index p) h T,(baseLayout p w q k hn).label x))).2 (Detect.flag (size p w q k)) = _
  simp only [Detect.extend,append,size,Detect.flag,low,high]

theorem tmp_clean (i : A) : ((frame h T w q k hn).label x).2 ((wire le w q).tmp i) = false :=
  pos_read le h T hn x (right p w _ i)

theorem src_prepared :
    (lit (heads.trans (wire le w q).src) ((frame h T w q k hn).label x)).2 ∘ (wire le w q).src =
      raw h T (blank p) (empty p w) (2*q) x := by
  funext i
  let v := wire le w q
  change Function.update _ (v.src (heads (coords x))) _ (v.src i) = _
  by_cases eq : i = heads (coords x)
  · subst i
    rw [Function.update_self]
    have f : ((frame h T w q k hn).label x).2 (v.src (heads (coords x))) = false :=
      pos_read le h T hn x (extend (heads (coords x)))
    change (! ((frame h T w q k hn).label x).2 (v.src (heads (coords x)))) = decide (coords x = coords x)
    rw [f,decide_eq_true rfl]
    rfl
  rw [Function.update_of_ne (v.src.injective.ne eq)]
  change ((frame h T w q k hn).label x).2 (pos le w q (extend i)) = _
  rw [pos_read]
  rcases i with i|i|i|i|i
  · rfl
  · rfl
  · rfl
  · rfl
  · change false = decide (coords x = i)
    exact (decide_eq_false (fun e => eq (congrArg heads e.symm))).symm

end
end Frodo.Security.SeedOnly.UniformGate.Stage
