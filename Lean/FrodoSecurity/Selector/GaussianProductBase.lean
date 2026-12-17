import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Selecting a public key as a function of one integer column

A selection kernel returns a probability for every possible assignment of the
secret and error coordinates in one column, including assignments that are
impossible for the original noise distribution. No efficiency or hardness
hypothesis enters the product inequalities in this file.
-/

namespace Frodo.Security.Gaussian

open Finset
noncomputable section

/-- Selection after drawing N independent coordinates of law P. Also used
for a subprobability mass such as the residual of a translated Gaussian. -/
def prob (N : ℕ) (K : (Fin N → ℤ) → ℝ) (P : ℤ → ℝ) : ℝ :=
  ∑' x, K x * ∏ i, P (x i)

/-- The *sum*, before averaging, of the 2N single-coordinate shifted tests.
The shift of the mass at coordinate i is the opposite of the shift of the
value, and both signs are included. -/
def shiftSum (N : ℕ) (K : (Fin N → ℤ) → ℝ) (ψ : ℤ → ℝ) (d : ℤ) : ℝ :=
  ∑' x, K x * ∑ i, (ψ (x i - d) + ψ (x i + d)) * ∏ j ∈ univ.erase i, ψ (x j)

variable {N : ℕ} {K : (Fin N → ℤ) → ℝ} {P Q : ℤ → ℝ}

theorem prob_nonneg (hK : ∀ x, 0 ≤ K x) (hP : ∀ k, 0 ≤ P k) :
    0 ≤ prob N K P :=
  tsum_nonneg fun x ↦ mul_nonneg (hK x) (prod_nonneg fun i _ ↦ hP (x i))

/-- A bounded nonnegative kernel is summable against the product law. -/
theorem summable_prob (hK : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hP : ∀ k, 0 ≤ P k) (hPs : Summable P) :
    Summable (fun x ↦ K x * ∏ i, P (x i)) := by
  apply summable_of_sum_le (c := (∑' k, P k) ^ N)
    (fun x ↦ mul_nonneg (hK x) (prod_nonneg fun i _ ↦ hP (x i)))
  intro t
  let s := t.biUnion fun x ↦ univ.image x
  have hsub : t ⊆ Fintype.piFinset (fun _ : Fin N ↦ s) := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i ↦
      mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  calc
    _ ≤ ∑ x ∈ t, ∏ i, P (x i) := sum_le_sum fun x _ ↦
      mul_le_of_le_one_left (prod_nonneg fun i _ ↦ hP (x i)) (hK1 x)
    _ ≤ (∑ k ∈ s, P k) ^ N := by
      rw [sum_pow']
      exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ prod_nonneg fun i _ ↦ hP (x i)
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun k _ ↦ hP k)
      (hPs.sum_le_tsum _ fun k _ ↦ hP k) _

end
end Frodo.Security.Gaussian
