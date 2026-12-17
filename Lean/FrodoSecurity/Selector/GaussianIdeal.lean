import Selector.GaussianTest
import SecurityProofs.Shared.DeferredSampling
import Batteries.Tactic.OpenPrivate

/-! # Replacing an ideal matrix oracle by one uniform matrix

The simulator samples a public index and a random table, overwrites that
one index with the challenge matrix, and preserves all repeated reads.
The test is allowed to depend on the entire table. Both branches have
exactly the joint law required in the ideal matrix-oracle experiment.
-/
namespace Frodo.Security.Gaussian

open GHS25.Selector.Shift GHS25.Selector.Shift.Law
open Frodo.Security.DeferredSampling
open Frodo.Security
open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling
noncomputable section

variable {N : ℕ} {S M Y : Type} [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype M] [Nonempty M]
  (A : M → (Fin N → ℤ) → Y)
  (T : ((S → M) × S) → Y → ℝ)

/-- Test given an ordinary matrix m and response y. -/
def plantMatrix (m : M) (y : Y) : ℝ :=
  (uniform S).avg fun s =>
    (uniform (S → M)).avg fun h => T (Function.update h s m, s) y

theorem plantMatrix_bounds (ht : ∀ z y, 0 ≤ T z y ∧ T z y ≤ 1) (m : M) (y : Y) :
    0 ≤ plantMatrix T m y ∧ plantMatrix T m y ≤ 1 :=
  avg_bounds _ fun _ => avg_bounds _ fun _ => ht _ _

private theorem meanEq {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    mean f = (uniform α).avg f := by
  simp only [mean, avg, uniform, ← Finset.mul_sum, div_eq_inv_mul, mul_one]

private theorem plant_average (f : ((S → M) × S) → M → ℝ) :
    (uniform ((S → M) × S)).avg (fun z => f z (z.1 z.2)) =
      (uniform M).avg fun m => (uniform S).avg fun s =>
        (uniform (S → M)).avg fun h => f (Function.update h s m, s) m := by
  simp only [← meanEq]
  rw [mean_prod, mean_comm, mean_comm (fun m s =>
    mean (fun h => f (Function.update h s m, s) m))]
  exact congrArg mean (funext fun s =>
    DeferredSampling.resample s (fun h m => f (h,s) m))

theorem plant_kernel (x : Fin N → ℤ) :
    kernel (fun z => A (z.1 z.2)) T x = kernel A (plantMatrix T) x :=
  plant_average (fun z m => T z (A m x))

theorem plant_gap [Fintype Y] [AddCommGroup Y] (ψ : ℤ → ℝ) :
    decisionGap (fun z => A (z.1 z.2)) T ψ = decisionGap A (plantMatrix T) ψ := by
  have hu := plant_average (fun z _ => (uniform Y).avg (T z))
  unfold decisionGap plantMatrix
  rw [funext (plant_kernel A T), hu]
  simp_rw [avg_comm (uniform Y) (uniform S), avg_comm (uniform Y) (uniform (S → M))]
  rfl

open private pair from Selector.GaussianTest

/-- Planting the matrix commutes with the balanced translation test.
Both branches, including all repeated oracle reads, use the same distribution
of tables with the challenge matrix at the chosen index. -/
theorem plant_test [AddCommGroup Y] (j : ℕ) (d : ℤ) (h : ℝ) :
    plantMatrix (test (fun z => A (z.1 z.2)) T j d h) =
      test A (plantMatrix T) j d h := by
  funext m y
  simp only [plantMatrix, test, pair, mix_avg, Function.update_self]

/-- Fully averaged ideal-table decision gap equals the gap of one test
on a uniform-matrix challenge, for any signed input law. -/
theorem plant_test_gap [Fintype Y] [AddCommGroup Y]
    (j : ℕ) (d : ℤ) (h : ℝ) (ψ : ℤ → ℝ) :
    decisionGap (fun z => A (z.1 z.2)) (test (fun z => A (z.1 z.2)) T j d h) ψ =
      decisionGap A (test A (plantMatrix T) j d h) ψ := by
  rw [plant_gap, plant_test]

end
end Frodo.Security.Gaussian
