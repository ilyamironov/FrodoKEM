import SecurityProofs.Quantum.Figure5.JointProgressBatch

/-! The same concrete monitor computes the registered score and supplies
the mark-blind clock. This discharges the public alignment obligation. -/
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
local notation "BI" => batchIso (p:=p) (W:=W) (n:=n)
local notation "BM" => batchMark (p:=p) (W:=W) (n:=n)
local notation "PO" => StoppedClock.publicOps (p:=p) (W:=W) (n:=n)
open Figure5MeasuredCCA (liftGate)

def publicNode (C : MonitorSetup p u cap) (s : Layer p W n) (xs : List (Slot u cap)) :
    Transport.Local B :=
  Transport.publicUnitary ((PO).prepare s) (BI C.cfg.g C.cfg.f s.active.toList)
    (framedBatch C s xs) (BM s.active.toList C.mD C.mF) (framedBatch_off C s xs)

/-- The clock covers exactly the visible union mark, including the dummy
typed addresses on unmatched tags. -/
theorem clock_mark_eq (C : MonitorSetup p u cap) (s : Layer p W n) :
    AddressClock.unionMark C.analysis.marks
      ((FullClock.publicStage PO C.clockInput s).label ()) =
      BM s.active.toList C.mD C.mF := by
  unfold FullClock.publicStage FullClock.Analysis.marks
  rw [Figure5BatchAddressClock.wireStage_union]
  ext i
  simp only [batchMark,visibleMark,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

def clockWitness (C : MonitorSetup p u cap) : FullClock.BatchWitness PO C.analysis where
  node := publicNode C
  index _ _ := Equiv.refl (Unit × Unit)
  ordinary_eq _ _ _ := rfl
  marked s _ := BM s.active.toList C.mD C.mF
  mass_eq s xs v := by simp only [publicNode,Transport.publicUnitary_mass]
  cover s _ := (clock_mark_eq C s).ge

/-- This equation is on *every* incoming ket, including those with a
marked address. The miss condition enters only in framedBatch_off. -/
theorem carry_public (C : MonitorSetup p u cap) (s : Layer p W n)
    (xs : List (Slot u cap)) (b : Bool) (v : V) :
    carry C xs (framedBatch C s xs b ((PO).prepare s v)) =
      StoppedClock.lanesPlain C.cfg.g (C.worlds b) s.active.toList
        (compute (liftGate s.prepare) (carry C xs v)) := by
  rw [(PO).prepare_eq s, ← carry_gate, carry, carry, StoppedClock.lanes_change]
  simp only [framedBatch, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
