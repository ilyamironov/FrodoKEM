import MatLarger
import MatHeaderDetect

/-! The extended register exposes each image test on one designated bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
open Frodo Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n : ℕ} {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}

theorem larger_test (h : Tape p) (T : Table p) (e : Layout wt B (Register p n))
    (E : Finset I) (S : Finset (Register p n))
    (ok : BasisTest e E (LinearIsometryEquiv.refl ℂ _) S) :
    BasisTest (extendLayout e) E
      (Assembly.gate h T (block (detector S))) (probeBit p (flag n)) := by
  intro i hi y hy
  change Assembly.gate h T (block (detector S)) (Loader.point (extend (e.label i))) y ≠ 0 at hy
  rw [point_single] at hy
  exact (correct h T S (e.label i) y hy).trans
    (ok i hi (e.label i) (by simp))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
