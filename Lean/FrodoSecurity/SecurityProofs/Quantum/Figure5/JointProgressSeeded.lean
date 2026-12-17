import SecurityProofs.Quantum.Figure5.JointProgress
import SecurityProofs.Quantum.Figure5.ScoreProgress

/-! The measured adaptive reduction all the way to seeded tests. -/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5Expansion Figure5MixtureSecurity Figure5SharedExpansion StoppedClock
open Figure5MultiParallelCPA (MultiSecrets multiMarked)
open Figure5SharedRows.Seeded (truePublic trueBody event)
open SHAKEMatrix (flat)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite
set_option maxRecDepth 8000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p : Profile} {W : Type} [Fintype W] [LinearOrder (Derive p)] {n u cap N : ℕ}

/-- The concrete public monitor discharges the last alignment condition.
The hardness terms in sourceClockCost are for the specified mixed tests. -/
theorem source_cca_bound_by_seeded_clock (base : Ietf.Primitives)
    (A : Parallel.Strategy p W n u) (cap D Q d : ℕ)
    (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin (u*cap) ≃ Slot u cap) (η : ℕ) :
    |source base A cap true - source base A cap false| ≤
      4 * Real.sqrt (((D:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*sourceClockCost base A D Q d ok pos slots (zeroMessage p) (secondMessage p) η) +
      duplicateKeyMass p base u + (u.choose 2 : ℝ) / Fintype.card (Field p) +
      2 * QuantumDecapInstrument.MeasuredComparison.jointBranchLoss p u (2*Q+Q+u*cap) d +
      2 * ((u*cap:ℕ):ℝ) * issueCost p (2*Q+d+u*cap) + Figure5ProspectiveCollision.tapeBudget p u cap :=
  source_cca_bound_by_seeded_clock_of_batch base A cap D Q d ok pos concreteAlignment
    (Classical.choice (work_nonempty base A)) slots _ _ (zero_ne_second p) η

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
