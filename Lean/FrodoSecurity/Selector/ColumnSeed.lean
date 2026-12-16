import Selector.FigureJoint

/-! A public-seed column challenge suffices even when the selector can
consult the whole public seed-derivation map. Program one entry at a
fresh master input. The other entries retain their joint law, including
all coincidences with the programmed seed. -/

open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean mean_comm)
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo

open private mean_uniform from Selector.FigureJoint
open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling

variable {Z S Y : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z] [Fintype S] [Nonempty S]

/-- On input the public seed and column, sample the hidden master and
the rest of the map locally. No search for a preimage is needed. -/
def publicSeedTest (T : (Z → S) → Z → Y → ℝ) (a : S) (y : Y) : ℝ :=
  (Law.uniform Z).avg fun z =>
    (Law.uniform (Z → S)).avg fun h => T (Function.update h z a) z y

theorem publicSeedTest_bounds (T : (Z → S) → Z → Y → ℝ)
    (valid : ∀ h z y, 0 ≤ T h z y ∧ T h z y ≤ 1) (a : S) (y : Y) :
    0 ≤ publicSeedTest T a y ∧ publicSeedTest T a y ≤ 1 :=
  Law.avg_bounds _ fun z => Law.avg_bounds _ fun h => valid (Function.update h z a) z y

private theorem insert_seed (f : (Z → S) → Z → S → ℝ) :
    mean (fun h => (Law.uniform Z).avg fun z => f h z (h z)) =
      (Law.uniform S).avg fun a => (Law.uniform Z).avg fun z =>
        (Law.uniform (Z → S)).avg fun h => f (Function.update h z a) z a := by
  simp only [← mean_uniform]
  refine (mean_comm (fun h z => f h z (h z))).trans ?_
  symm
  refine (mean_comm (fun a z => mean fun h => f (Function.update h z a) z a)).trans ?_
  exact congrArg mean (funext fun z => (DeferredSampling.resample z (fun h a => f h z a)).symm)

/-- Both branches have exactly the public-seed game probabilities when the
matrix generator depends on the derived seed alone. The test can still
depend arbitrarily on the map and master. -/
theorem jointSeedGap_eq_seedColumnGap {D n : ℕ}
    (A : (Z → S) → Z → Design (Residue D) n) (Gen : S → Design (Residue D) n)
    (law : ∀ h z, A h z = Gen (h z)) (χ : Law (Residue D))
    (T : (Z → S) → Z → PKE.Vec D n → ℝ) :
    jointSeedGap A χ T = seedColumnGap Gen χ (publicSeedTest T) := by
  have real := insert_seed (fun h z a => (χ.iid (Fin n)).avg fun s =>
    (χ.iid (Fin n)).avg fun e => T h z (PKE.colFrom (Gen a) s e))
  have flat := insert_seed (fun h z _ => (Law.uniform (PKE.Vec D n)).avg (T h z))
  unfold jointSeedGap seedColumnGap publicSeedTest
  simp only [law, real, flat]
  simp_rw [Law.avg_comm (Law.uniform (Z → S)) (χ.iid (Fin n)),
    Law.avg_comm (Law.uniform Z) (χ.iid (Fin n)),
    Law.avg_comm (Law.uniform (Z → S)) (Law.uniform (PKE.Vec D n)),
    Law.avg_comm (Law.uniform Z) (Law.uniform (PKE.Vec D n))]

end GHS25.Selector.Shift.Frodo
