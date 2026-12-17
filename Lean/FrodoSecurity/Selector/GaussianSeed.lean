import Selector.GaussianRisk
import Selector.ColumnSeed

/-! # The Gaussian decision test for a public matrix seed

Only the planted column uses the rounded normal distribution. Every
other column, including the seven with the same public key, uses the
honest coefficient law. Public matrix seeds need not be distinct. -/
open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean)
open GHS25.Selector GHS25.Selector.Shift GHS25.Selector.Shift.Frodo
open scoped Classical GHS25.Selector.Shift.Frodo
namespace Frodo.Security.Gaussian
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 10000

open private insert_seed from Selector.ColumnSeed
open private mean_uniform from Selector.FigureJoint

variable {Z S V : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [Fintype S] [Nonempty S] [Fintype V] {D n u : ℕ} [NeZero u]
  (Q : (Z → S) → SeedRule (Fin u) Z D n)
  (A : (Z → S) → Z → Design (Residue D) n)
  (Gen : S → Design (Residue D) n) (χ : Law (Residue D))

/-- Finite output of an integer tape (error, negative secret).
The two halves are iid and each rounded Gaussian bin is even. -/
def column (a : S) (x : Fin (n+n) → ℤ) : PKE.Vec D n :=
  response (Gen a) (fun i => (x i : Residue D))

omit [Fintype S] [Nonempty S] in
theorem column_add (a : S) (x v : Fin (n+n) → ℤ) :
    column Gen a (x+v) = column Gen a x + column Gen a v := by
  unfold column
  rw [← response_add]
  congr 1
  ext i
  simp

/-- Simulate the public map with the supplied seed planted at one
uniform master input, then perform the original public-key selection. -/
def seedTest (a : S) (y : PKE.Vec D n) : ℝ :=
  publicSeedTest (fun h => ((Q h).experiment (A h) χ).test) a y

theorem seedTest_bounds (a : S) (y : PKE.Vec D n) :
    0 ≤ seedTest Q A χ a y ∧ seedTest Q A χ a y ≤ 1 :=
  publicSeedTest_bounds _ (fun _ _ _ => Experiment.test_bounds _ _ _) _ _

theorem seed_identity (fixed : ∀ h z, A h z = Gen (h z)) (x : Fin (n+n) → ℤ) :
    kernel (column Gen) (seedTest Q A χ) x =
      (Law.uniform (Z → S)).avg (fun h => ((Q h).experiment (A h) χ).K
        (fun i => (x i : Residue D))) := by
  have id := insert_seed (fun h z a => ((Q h).experiment (A h) χ).test z (column Gen a x))
  rw [mean_uniform] at id
  refine id.symm.trans ?_
  apply congrArg (Law.avg _)
  funext h
  apply congrArg (Law.avg _)
  funext z
  change _ = ((Q h).experiment (A h) χ).test z (response (A h z) _)
  rw [fixed]
  rfl

/-- Absolute acceptance differences of ten ordinary public-seed tests.
Their inputs are a seed and a response, never the integer tape. -/
def SeedGaps (d c : ℕ) (e : ℝ) : Prop :=
  ∀ j : ℕ, j < 10 → decisionGap (column Gen)
    (test (column Gen) (seedTest Q A χ) j d (c/2^21)) bin ≤ e

theorem seeded_test_valid {d c : ℕ} {B l : ℝ} (hp : profile d c B l) (hn : n = 640)
    (j : ℕ) (hj : j < 10) (a : S) (y : PKE.Vec D n) :
    let t := test (column Gen) (seedTest Q A χ) j d (c/2^21) a y
    0 ≤ t ∧ t ≤ 1 := by
  apply test_bounds _ _ (seedTest_bounds Q A χ) hj _ _ (by positivity)
  rw [hn]
  simpa using hp.range.2.2.2

end
end Frodo.Security.Gaussian
