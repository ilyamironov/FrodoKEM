import Selector.Product

/-!
# Sum of the frequency bounds

Each active frequency admits a change of law with a separately certified
moment estimate. The inactive frequencies need only a nonnegative mark.
The same public selection kernel is used throughout. The only input
concerning the error function is its pointwise frequency envelope.
-/

open Finset

noncomputable section
namespace GHS25.Selector.Frequency

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
  {N α : ℕ} {χ : X → ℝ} {ρ m : J → X → ℝ} {K h : (Fin N → X) → ℝ}
  {c U M : J → ℝ} {u e : ℝ}

/-- On active frequencies choose the better of the unconditional bound
and the moment bound. Elsewhere, use only the unconditional bound. -/
def bound (N : ℕ) (active : Finset J) (χ : X → ℝ) (c : J → ℝ)
    (m : J → X → ℝ) (U M : J → ℝ) (u : ℝ) : ℝ :=
  ∑ j, c j * (if j ∈ active then
    min (u * (∑ y, χ y * m j y) ^ N) (U j * M j ^ N)
    else u * (∑ y, χ y * m j y) ^ N)

/-- Nonnegativity allows the aggregate to be inserted into further
resource and failure estimates. -/
theorem bound_nonneg (N : ℕ) (active : Finset J)
    (hχ : ∀ x, 0 ≤ χ x) (hc : ∀ j, 0 ≤ c j) (hm : ∀ j x, 0 ≤ m j x)
    (hu : 0 ≤ u) (hU : ∀ j ∈ active, 0 < U j) (hM : ∀ j ∈ active, 0 ≤ M j) :
    0 ≤ bound N active χ c m U M u := by
  apply sum_nonneg
  intro j _
  apply mul_nonneg (hc j)
  have raw_nn := mul_nonneg hu
    (pow_nonneg (sum_nonneg (s := univ) fun x _ => mul_nonneg (hχ x) (hm j x)) N)
  by_cases hj : j ∈ active
  · rw [ite_eq_left hj]
    exact le_min raw_nn (mul_nonneg (hU j hj).le (pow_nonneg (hM j hj) N))
  · rw [ite_eq_right hj]
    exact raw_nn

/-- Sum over all frequencies. Only active frequencies incur LWE tests.
The common factor in front of the sum uses a uniform bound `e` on
the decision gaps, independent of the number of frequencies. -/
theorem aggregate (active : Finset J)
    (hχ : ∀ x, 0 ≤ χ x) (hc : ∀ j, 0 ≤ c j) (hm : ∀ j x, 0 ≤ m j x)
    (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (henv : ∀ x, h x ≤ ∑ j, c j * ∏ i, m j (x i))
    (hu : 0 < u) (he : 0 ≤ e) (hα : 1 ≤ α)
    (hρ : ∀ j ∈ active, ∀ x, 0 ≤ ρ j x)
    (hpos : ∀ j ∈ active, ∀ x, 0 < χ x → 0 < ρ j x)
    (hU : ∀ j ∈ active, 0 < U j) (hM : ∀ j ∈ active, 0 ≤ M j)
    (hs : ∀ j ∈ active, ∑ x, (∏ i, ρ j (x i)) * K x ≤ 1 / u + 2 * e)
    (hmom : ∀ j ∈ active, ∑ x, ρ j x * (χ x * m j x / ρ j x) ^ α ≤ M j ^ α)
    (hroot : ∀ j ∈ active, u ≤ U j ^ α) :
    u * (∑ x, (∏ i, χ (x i)) * K x * h x) ≤
      (1 + 2 * u * e) * bound N active χ c m U M u := by
  let T (j : J) := ∑ x, (∏ i, χ (x i)) * K x * (∏ i, m j (x i))
  have hfactor : 1 ≤ 1 + 2 * u * e := le_add_of_nonneg_right (by positivity)
  have hfreq (j : J) :
      u * T j ≤ (1 + 2 * u * e) * (if j ∈ active then
        min (u * (∑ y, χ y * m j y) ^ N) (U j * M j ^ N)
        else u * (∑ y, χ y * m j y) ^ N) := by
    have hraw : u * T j ≤
        (1 + 2 * u * e) * (u * (∑ y, χ y * m j y) ^ N) := by
      have hraw_nn : 0 ≤ ∑ y, χ y * m j y :=
        sum_nonneg fun y _ => mul_nonneg (hχ y) (hm j y)
      exact (mul_le_mul_of_nonneg_left (Product.raw hχ (hm j) hk1) hu.le).trans
        (le_mul_of_one_le_left (by positivity) hfactor)
    by_cases hj : j ∈ active
    · rw [ite_eq_left hj]
      have ht := Product.tilted hχ (hρ j hj) (hpos j hj) (hm j) hk hk1 hα hu he
        (hU j hj) (hM j hj) (hs j hj) (hmom j hj) (hroot j hj)
      rcases le_total (u * (∑ y, χ y * m j y) ^ N) (U j * M j ^ N) with l | l
      · rw [min_eq_left l]
        exact hraw
      · rw [min_eq_right l, ← mul_assoc, mul_comm u (T j)]
        exact (le_div_iff₀ hu).mp ht
    · rw [ite_eq_right hj]
      exact hraw
  calc
    _ ≤ u * (∑ x, (∏ i, χ (x i)) * K x * (∑ j, c j * ∏ i, m j (x i))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (henv x)
          (mul_nonneg (prod_nonneg fun i _ => hχ (x i)) (hk x))) hu.le
    _ = ∑ j, c j * (u * T j) := by
      simp only [T, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      unfold bound
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      exact (mul_le_mul_of_nonneg_left (hfreq j) (hc j)).trans_eq (mul_left_comm _ _ _)

end GHS25.Selector.Frequency
end
