import SecurityProofs.Quantum.Figure5.JointProgress
import SecurityProofs.Quantum.Figure5.JointProgressTest

/-! Adaptive parallel CCA security in terms of one multi-target CPA test. -/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Figure5Profile Figure5QuantumCPA
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite
set_option maxRecDepth 8000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 500000
variable {p : Profile} {W : Type} [Fintype W] [LinearOrder (Derive p)] {n u cap N : ℕ}

/-- The source is the actual Figure 5 adaptive parallel game with fixed
Gen and shared ideal expansion. The public ports are G₁, G₂ and F. The
tested CPA experiment permits the same expansion during simulation. -/
theorem source_cca_bound_by_pke (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (cap D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) :
    |source base A cap true - source base A cap false| ≤
      4*Real.sqrt (((D:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*
        (clockPkeAdv base A D Q d ok pos slots + clockGuess p u cap)) +
      duplicateKeyMass p base u + (u.choose 2 : ℝ) / Fintype.card (Field p) +
      2 * QuantumDecapInstrument.MeasuredComparison.jointBranchLoss p u (2*Q+Q+u*cap) d +
      2 * ((u*cap:ℕ):ℝ) * issueCost p (2*Q+d+u*cap) + Figure5ProspectiveCollision.tapeBudget p u cap := by
  apply (source_cca_bound_by_clock base A cap D Q d ok pos).trans
  have h := expectedRecovery_le_pke base A D Q d ok pos slots _ _ (zero_ne_second p)
  gcongr

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
