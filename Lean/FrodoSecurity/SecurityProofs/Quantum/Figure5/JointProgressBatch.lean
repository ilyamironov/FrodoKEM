import SecurityProofs.Quantum.Figure5.MeasuredLaneFrame
import SecurityProofs.Quantum.Figure5.SourceClockBound

/-!
# A concrete public monitor for the adaptive Figure 5 game

One union projector examines every active lane of a prepared layer. On
the unmarked subspace, each typed lane preserves the joint miss and
commutes with the whole stack of planted cells. On arbitrary states the
conjugated unitary implements the framed public interpreter exactly.
This constructs the local alignment required by the source comparison.
-/

namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Games Figure5Profile Figure5QuantumCPA QuantumPuncture QuantumDecapInstrument
open QuantumParallel.Shared QROM QuantumDecapInstrument.Sequence QuantumDecapInstrument.Aligned
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite
set_option maxRecDepth 8000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {p : Profile} {W : Type} [Fintype W] [LinearOrder (Derive p)] {n u cap : ℕ}
local notation "B" => Basis p W n
local notation "V" => IssuanceState p (Parallel.Work p W n)
local notation "L" => Wire p W n
local notation "Φ" => frameIso (X:=Derive p) (Y:=Pair p) (Z:=L)
local notation "BI" => batchIso (p:=p) (W:=W) (n:=n)
local notation "BM" => batchMark (p:=p) (W:=W) (n:=n)

private theorem unit_id {I : Type} [Fintype I] (v : State I) :
    (LinearIsometryEquiv.refl ℂ _) v = v := rfl

/-- The induction keeps the *same* all-lanes projector. No intermediate
query between lanes is observed and no distinctness of cells is needed. -/
theorem batch_joint_miss (js all : List (Fin n)) (sub : ∀ j ∈ js, j ∈ all)
    (S : Finset (Derive p)) (T : Finset (Final p)) (g : G₁ p) (f h : F p)
    (off : ∀ a ∉ T, h a = f a) (xs : List (Derive p × Pair p))
    (marked : ∀ e ∈ xs, e.1 ∈ S) (v : V)
    (support : Supported (X:=Derive p) (Y:=Pair p) (Z:=L) (Miss all S T) v) :
    BI g h js (Φ xs v) = Φ xs (BI g f js v) := by
  induction js generalizing v with
  | nil => simp only [batchIso,unit_id]
  | cons j js ih =>
    have member := sub j (List.mem_cons_self ..)
    have tail : ∀ i ∈ js, i ∈ all := fun i hi => sub i (List.mem_cons_of_mem _ hi)
    have rest := ih tail _ (lane_keeps (W:=W) j all S T g f v support)
    simp only [batchIso, LinearIsometryEquiv.trans_apply,
      lane_joint_miss j all member S T g f h off xs marked v support,rest]

/-- Insert the history's frames, run the actual batch using this branch's
final hash, and undo the frames. The ordinary clock uses neither frames
nor the programmed hash. -/
def framedBatch (C : MonitorSetup p u cap) (s : Layer p W n)
    (xs : List (Slot u cap)) (b : Bool) : Unitary B :=
  let a := Φ (C.frames xs)
  (a.trans (BI C.cfg.g (C.worlds b) s.active.toList)).trans a.symm

theorem framedBatch_off (C : MonitorSetup p u cap) (s : Layer p W n)
    (xs : List (Slot u cap)) (b : Bool) (v : V) :
    framedBatch C s xs b (keep (BM s.active.toList C.mD C.mF) v) =
      BI C.cfg.g C.cfg.f s.active.toList (keep (BM s.active.toList C.mD C.mF) v) := by
  have h := batch_joint_miss s.active.toList s.active.toList (fun _ hj => hj)
    C.mD C.mF C.cfg.g C.cfg.f (C.worlds b) (C.offF b) (C.frames xs) (C.cover xs)
    _ (keep_supported (X:=Derive p) (Y:=Pair p) (Z:=L) (Miss s.active.toList C.mD C.mF) v)
  simp only [framedBatch, LinearIsometryEquiv.trans_apply, batchMark, h,
    LinearIsometryEquiv.symm_apply_apply]

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
