import SecurityProofs.Quantum.Figure5.MeasuredMultiSource
import SecurityProofs.Quantum.Figure5.JointProgressCPA
import SecurityProofs.Quantum.Figure5.JointProgressSeeded
import Selector.DuplicateQuantum

/-! # Two bounds on one stopped experiment
Return to the library's real/random Figure 5 multiGame on the compiled
parallel controller. Choose the smaller estimate on the recovery
probability and charge actual duplicate keys once for either route. -/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Games Figure5Profile Figure5QuantumCPA QuantumPuncture QuantumDecapInstrument
open Figure5Expansion StoppedClock
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
set_option maxRecDepth 8500
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1450000
variable {p : Profile} {W : Type} [Fintype W] {n u : ℕ}

/-- The Boolean in multiGame indicates random keys. The Boolean in
the parallel source indicates real keys. -/
def measuredAdv (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (cap : ℕ) : ℝ :=
  let B := compileStrategy A
  let prob := QuantumMultiSource.multiGame base B.initial (fun pk => encode (B.play pk)) cap
  |prob false - prob true|

theorem measuredAdv_eq (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (cap : ℕ) :
    measuredAdv base A cap = |source base A cap true - source base A cap false| := by
  rw [source_eq, source_eq, source_eq_multiGame, source_eq_multiGame]
  rfl

variable [LinearOrder (Derive p)]
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite

/-- One joint reduction for all slots. No local batch witness or
independence of the users' shared expansion tables is assumed. -/
theorem multiGame_joint (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (cap D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin (u*cap) ≃ Slot u cap) (η : ℕ) :
    measuredAdv base A cap ≤
      4 * Real.sqrt (((D:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*
        min (clockPkeAdv base A D Q d ok pos slots + clockGuess p u cap)
          (sourceClockCost base A D Q d ok pos slots (zeroMessage p) (secondMessage p) η)) +
      (u.choose 2 : ℝ) * (seedMass p + 1/2^Spreadness.gamma (SamplerLaw.level p)) +
      (u.choose 2 : ℝ) / Fintype.card (Field p) +
      2 * MeasuredComparison.jointBranchLoss p u (2*Q+Q+u*cap) d +
      2 * ((u*cap:ℕ):ℝ) * issueCost p (2*Q+d+u*cap) + Figure5ProspectiveCollision.tapeBudget p u cap := by
  rw [measuredAdv_eq]
  apply (source_cca_bound_by_clock base A cap D Q d ok pos).trans
  have h := le_min (expectedRecovery_le_pke base A D Q d ok pos slots _ _ (zero_ne_second p))
    (expectedRecovery_le_seeded base A cap D Q d ok pos slots _ _ (zero_ne_second p) η)
  have dup := duplicateKeyMass_le p base u
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left h (by positivity))) (by norm_num)) dup) le_rfl) le_rfl) le_rfl) le_rfl

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
