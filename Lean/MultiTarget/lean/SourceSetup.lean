import SecurityProofs.Quantum.Figure5.MeasuredMultiParallel

/-! The shared draw before the challenge and hash tapes are averaged. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
open private Figure5QuantumCPA.mean_bind Figure5QuantumCPA.mean_pure
  from SecurityProofs.Quantum.Figure5.QuantumRecovery
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 690000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite

abbrev Setup (p : Profile) (u : ℕ) :=
  (Fin u → KeyCoins p) × Figure5Expansion.Table p × G₁ p

def law (p : Profile) (u : ℕ) : PMF (Setup p u) :=
  (flat (Fin u → KeyCoins p)).bind fun coins => (tableLaw p).bind fun T =>
    (flat (G₁ p)).bind fun g => PMF.pure (coins,T,g)

variable {p : Profile} {u : ℕ}

/-- The private tape and final hash are overwritten in actualMean. -/
def cfg (base : Ietf.Primitives) (c : ℕ) (θ : Setup p u) : Config p u c :=
  generate (primitives p base θ.2.1) θ.1 (Classical.arbitrary _) θ.2.2 (Classical.arbitrary _)

theorem mean_law [Fintype (Setup p u)] (f : Setup p u → ℝ) :
    mean (law p u) f = mean (flat (Fin u → KeyCoins p)) fun coins =>
      mean (tableLaw p) fun T => mean (flat (G₁ p)) fun g => f (coins,T,g) := by
  simp only [law,Figure5QuantumCPA.mean_bind,Figure5QuantumCPA.mean_pure]

end
end Frodo.Security.SeedOnly.Wire
