import SourceLaw

/-!
The batched CCA game with access to the shared expansion oracle.

A strategy is evaluated at the same T as the challenger. This representation
allows arbitrary dependence on T for the statistical result. To use the
computational bound we will additionally require a single bounded-query
program across the key tables. No change to the transform oracle is needed.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Figure5MeasuredCCA (mean_switch mean_xof)
open Frodo.KEM (Profile)
open Games
open private align from SourceLaw
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 4800
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]
    (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u) (c : ℕ)

/-- The oracle used by the adversary, the keys, challenges and decapsulation
is sampled once. The other public calls go through the tagged transform port. -/
def publicSource (b : Bool) : ℝ :=
  mean (flat (Fin u → KeyCoins p)) fun coins => mean (flat (Tape p u c)) fun tape =>
    mean (tableLaw p) fun T => mean (flat (Figure5QuantumCPA.Raw p)) fun raw =>
      let pr := primitives p base T
      let v := restrictions p raw
      let a := generate pr coins tape v.1 v.2.2
      Parallel.batched pr a b v.2.1 ((A T).play a.pubs) Hist.empty ((A T).initial a.pubs)

def publicAdv : ℝ :=
  |publicSource base A c true - publicSource base A c false|

/-- Conservativity for a circuit with no direct expansion port. -/
theorem publicAdv_constant (B : Parallel.Strategy p W n u) :
    publicAdv base (fun _ => B) c = Parallel.ScoreCarry.measuredAdv base B c := by
  rw [Parallel.ScoreCarry.measuredAdv_eq]
  rfl

variable [Fintype (Setup p u)]

/-- Evaluate each oracle gate only after fixing T. The outer expectation is
still over the joint setup, not an independent copy of T for the reduction. -/
theorem publicSource_eq_mean (b : Bool) :
    publicSource base A c b = mean (law p u) (fun θ => actual base (A θ.2.1) c θ b) := by
  rw [mean_law,publicSource]
  apply congrArg (mean _)
  funext coins
  rw [mean_switch _ (tableLaw p)]
  apply congrArg (mean _)
  funext T
  let score := fun (g : G₁ p) (tape : Tape p u c) (f : F p) (h : G₂ p) =>
    let pr := primitives p base T
    let a := generate pr coins tape g f
    Parallel.batched pr a b h ((A T).play a.pubs) Hist.empty ((A T).initial a.pubs)
  have normalize (g : G₁ p) : actual base (A T) c (coins,T,g) b =
      mean (flat (Tape p u c)) fun tape => mean (flat (F p)) fun f =>
        mean (flat (G₂ p)) (score g tape f) := by
    unfold actual actualMean
    exact align _ _ _ _ _ _ (score g)
  change _ = mean (flat (G₁ p)) (fun g => actual base (A T) c (coins,T,g) b)
  simp only [normalize]
  rw [mean_switch (flat (G₁ p)) (flat (Tape p u c))]
  apply congrArg (mean _)
  funext tape
  let eval := fun (g : G₁ p) (h : G₂ p) (f : F p) =>
    let pr := primitives p base T
    let a := generate pr coins tape g f
    Parallel.batched pr a b h ((A T).play a.pubs) Hist.empty ((A T).initial a.pubs)
  change (mean (flat (Figure5QuantumCPA.Raw p)) fun raw =>
    let v := restrictions p raw; eval v.1 v.2.1 v.2.2) = _
  rw [mean_xof eval]

end
end Frodo.Security.SeedOnly.Wire
