import SecurityProofs.Quantum.Figure5.JointProgressCarry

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

open private Figure5MeasuredMulti.Parallel.lane Figure5MeasuredMulti.Parallel.lanes
  from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel

/-- The ordinary lane interpreter is the continuation semantics of the
serialized typed public operations. -/
private theorem framed_lanes (pr : Ietf.Primitives) (cfg : Config p u cap)
    (core : CoreTape p u cap) (c : Slot u cap → Figure5MeasuredCCA.Cipher p)
    (z : KeyTape p u cap) (js : List (Fin n)) (t : Parallel.Seq p W n u)
    (h : History p u cap) (v : V) :
    framedScore true pr cfg core c z (Figure5MeasuredMulti.Parallel.lanes js t) h v =
      framedScore true pr cfg core c z t h (StoppedClock.lanesPlain cfg.g cfg.f js v) := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih =>
    simp only [Figure5MeasuredMulti.Parallel.lanes, Figure5MeasuredMulti.Parallel.lane, framedScore, tapeRun, StoppedClock.lanesPlain]
    exact ih (StoppedClock.lanePlain cfg.g cfg.f j v)

private theorem deterministic_world {I : Type} [Fintype I] (prepare reference : Unitary I)
    (world : Bool → Unitary I) (mark : Finset I)
    (agree : ∀ b v, world b (keep mark v) = reference (keep mark v))
    (b : Bool) (v : State I) (o : (Transport.publicUnitary prepare reference world mark agree).Out) :
    (Transport.publicUnitary prepare reference world mark agree).world b v o = world b (prepare v) := rfl

def scoreBatch (C : MonitorSetup p u cap) : Batch (W:=W) (n:=n) C where
  op := publicNode C
  layerScore := by
    intro s xs b k h v
    let : Unique (publicNode C s xs).Out := by
      change Unique (Unit × Unit)
      exact ⟨⟨((),())⟩,fun t => Subsingleton.elim t _⟩
    rw [Fintype.sum_unique]
    simp only [publicNode,deterministic_world,carry_public]
    simp only [Parallel.compile, framedScore, tapeRun]
    exact (framed_lanes C.pr {C.cfg with f := C.worlds b} C.core C.c C.out
      s.active.toList (Parallel.compile k) h (compute (liftGate s.prepare) (carry C xs v))).symm

/-- The two proof records share the same local node by construction. -/
def concreteAlignment (C : MonitorSetup p u cap) : LocalAlignment (W:=W) (n:=n) C where
  score := scoreBatch C
  clock := clockWitness C
  same _ _ := rfl
  kind _ _ := rfl

/-- A normalized input state supplies the scratch basis point used in
the extraction estimate. The witness is independent of the real run. -/
theorem work_nonempty (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) :
    Nonempty (Parallel.Work p W n) := by
  by_contra h
  let o := AlgebraicIetf.ops p base
  let pk : Fin u → Pub p := fun _ =>
    (Algebraic.pkeKeygen o (o.matrixSeed (Vector.replicate 16 0)) (Vector.replicate p.seedSEBytes 0)).1
  have v : A.initial pk = 0 := by ext i; exact (h ⟨i⟩).elim
  have hn := A.unit pk
  simp [v] at hn

/-- The authentic adaptive Figure 5 CCA bound with no public-batch witness
left to supply. The recovery probability is that of the ordinary clock. -/
theorem source_cca_bound_by_clock (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (cap D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d)
    (pos : 0 < 2*Q+2*d) :
    |source base A cap true - source base A cap false| ≤
      4*Real.sqrt (((D:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*expectedRecovery base A cap D Q d ok) +
      duplicateKeyMass p base u + (u.choose 2 : ℝ) / Fintype.card (Field p) +
      2 * QuantumDecapInstrument.MeasuredComparison.jointBranchLoss p u (2*Q+Q+u*cap) d +
      2 * ((u*cap:ℕ):ℝ) * issueCost p (2*Q+d+u*cap) + Figure5ProspectiveCollision.tapeBudget p u cap :=
  source_cca_bound_by_clock_of_batch base A cap D Q d ok pos concreteAlignment
    (Classical.choice (work_nonempty base A))

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
