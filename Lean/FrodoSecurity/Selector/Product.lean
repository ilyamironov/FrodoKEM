import Selector.Holder

/-!
# Product change of law for the public selection test

A tape consists of N independently sampled coordinates.  The same
kernel K gives the conditional probability of selection given the tape
in both experiments.  A kernel may average arbitrary remaining random
choices, including quantum observations.
-/

open Finset

namespace GHS25.Selector.Product

variable {X : Type*} [Fintype X] {N α : ℕ}
  {χ ρ m : X → ℝ} {K : (Fin N → X) → ℝ}

/-- Without any information about selection, discard the kernel and
factor the resulting expectation. -/
theorem raw (hχ : ∀ x, 0 ≤ χ x) (hm : ∀ x, 0 ≤ m x) (hk1 : ∀ x, K x ≤ 1) :
    ∑ x, (∏ i, χ (x i)) * K x * (∏ i, m (x i)) ≤ (∑ y, χ y * m y) ^ N := by
  rw [Fintype.sum_pow]
  apply sum_le_sum
  intro x _
  rw [prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hm (x i))
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => hχ (x i)) (hk1 x)

omit [Fintype X] in
/-- At points where both laws vanish the choice 0 / 0 = 0 is harmless. -/
private theorem restore (hχ : ∀ x, 0 ≤ χ x) (hpos : ∀ x, 0 < χ x → 0 < ρ x)
    (m : X → ℝ) (x : X) :
    ρ x * (χ x * m x / ρ x) = χ x * m x := by
  rcases (hχ x).eq_or_lt with hzero | hlt
  · rw [← hzero, zero_mul, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ (hpos x hlt).ne'

/-- Exact change of law, including non-full support. -/
theorem change (hχ : ∀ x, 0 ≤ χ x) (hpos : ∀ x, 0 < χ x → 0 < ρ x)
    (m : X → ℝ) (K : (Fin N → X) → ℝ) :
    ∑ x, (∏ i, χ (x i)) * K x * (∏ i, m (x i)) =
      ∑ x, (∏ i, ρ (x i)) * K x * (∏ i, χ (x i) * m (x i) / ρ (x i)) := by
  apply sum_congr rfl
  intro x _
  rw [mul_right_comm _ (K x), mul_right_comm _ (K x) (∏ i, χ (x i) * m (x i) / ρ (x i))]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  simp only [restore hχ hpos m]

/-- Product moments reduce to a scalar moment raised to the tape length. -/
theorem moment (ρ f : X → ℝ) (N α : ℕ) :
    ∑ x : Fin N → X, (∏ i, ρ (x i)) * (∏ i, f (x i)) ^ α =
      (∑ y, ρ y * f y ^ α) ^ N := by
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib, prod_pow]

/-- The one-column estimate with a selection kernel controlled under
the shifted law.  In the Frodo application the tape length is 2n. -/
theorem tilted {u e U M : ℝ}
    (hχ : ∀ x, 0 ≤ χ x) (hρ : ∀ x, 0 ≤ ρ x)
    (hpos : ∀ x, 0 < χ x → 0 < ρ x) (hm : ∀ x, 0 ≤ m x)
    (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hα : 1 ≤ α) (hu : 0 < u) (he : 0 ≤ e) (hU : 0 < U) (hM : 0 ≤ M)
    (hs : ∑ x, (∏ i, ρ (x i)) * K x ≤ 1 / u + 2 * e)
    (hmom : ∑ x, ρ x * (χ x * m x / ρ x) ^ α ≤ M ^ α) (hroot : u ≤ U ^ α) :
    ∑ x, (∏ i, χ (x i)) * K x * (∏ i, m (x i)) ≤
      (1 + 2 * u * e) * U * (M ^ N) / u := by
  rw [change hχ hpos m K]
  let f := fun x => χ x * m x / ρ x
  have hf (x : X) : 0 ≤ f x := div_nonneg (mul_nonneg (hχ x) (hm x)) (hρ x)
  refine Holder.weighted (p := fun x : Fin N → X => ∏ i, ρ (x i)) (a := K)
    (f := fun x : Fin N → X => ∏ i, f (x i)) (fun x => prod_nonneg fun i _ => hρ (x i))
    hk hk1 (fun x => prod_nonneg fun i _ => hf (x i))
    hα hu he hU (pow_nonneg hM N) hs ?_ hroot
  rw [moment ρ f, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀
    (sum_nonneg fun x _ => mul_nonneg (hρ x) (pow_nonneg (hf x) α)) hmom N

end GHS25.Selector.Product
