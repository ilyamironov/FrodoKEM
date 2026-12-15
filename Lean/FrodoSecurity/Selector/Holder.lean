import Selector.Base

/-!
# Integer-moment selection bound

A selection probability may depend on the entire observed tape.  The
argument needs only its mass under the shifted law and a moment bound
on the likelihood ratio times the nonnegative mark.  All exponents are
natural numbers, so the certificate can supply upper bounds on roots
by proving integer-power inequalities.
-/

open Finset

namespace GHS25.Selector.Holder

variable {Ω : Type*} [Fintype Ω] {p a f : Ω → ℝ} {α : ℕ}

/-- Young's inequality with one factor a selection probability.
The last step uses `a ≤ 1` to discard that factor in the moment. -/
private theorem scaled_atom {p a f V : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hf : 0 ≤ f)
    (hV : 0 < V) (α : ℕ) :
    (α : ℝ) * (p * a * f / V) ≤
      ((α : ℝ) - 1) * (p * a) + p * f ^ α / V ^ α := by
  have hx : 0 ≤ f / V := div_nonneg hf hV.le
  have hy := one_add_mul_le_pow (show -2 ≤ f / V - 1 by linarith) α
  rw [show 1 + (f / V - 1) = f / V by ring] at hy
  have hy' : (α : ℝ) * (f / V) ≤ (α : ℝ) - 1 + (f / V) ^ α := by
    linarith
  calc
    (α : ℝ) * (p * a * f / V) = p * a * ((α : ℝ) * (f / V)) := by ring
    _ ≤ p * a * ((α : ℝ) - 1 + (f / V) ^ α) :=
      mul_le_mul_of_nonneg_left hy' (mul_nonneg hp ha)
    _ = ((α : ℝ) - 1) * (p * a) + a * (p * f ^ α / V ^ α) := by
      rw [div_pow]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (by positivity) ha1)

/-- A normalized Hölder bound with admissible upper bounds `c` and `V`.
The zero-moment case does not require strict positivity of `V`. -/
theorem normalized {c V : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hf : ∀ x, 0 ≤ f x) (hα : 1 ≤ α) (hV : 0 ≤ V)
    (hs : ∑ x, p x * a x ≤ c)
    (hm : ∑ x, p x * f x ^ α ≤ c * V ^ α) :
    ∑ x, p x * a x * f x ≤ c * V := by
  rcases hV.eq_or_lt with hzero | hpos
  · subst V
    rw [zero_pow (Nat.ne_of_gt hα), mul_zero] at hm
    have hnn : ∀ x ∈ (univ : Finset Ω), 0 ≤ p x * f x ^ α :=
      fun x _ => mul_nonneg (hp x) (pow_nonneg (hf x) _)
    have hz := (sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hm (sum_nonneg hnn))
    rw [mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro x hx
    rcases mul_eq_zero.mp (hz x hx) with hp0 | hf0
    · rw [hp0, zero_mul, zero_mul]
    · rw [(pow_eq_zero_iff (Nat.ne_of_gt hα)).mp hf0, mul_zero]
  have hα' : 1 ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
  have hsum := sum_le_sum (s := univ) fun x _ =>
    scaled_atom (hp x) (ha x) (ha1 x) (hf x) hpos α
  simp only [sum_add_distrib, div_eq_mul_inv, ← mul_sum, ← sum_mul] at hsum
  have hnorm : (∑ x, p x * f x ^ α) * (V ^ α)⁻¹ ≤ c := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos hpos _)).mpr hm
  have hbound := hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hα')) hnorm)
  apply (div_le_iff₀ hpos).mp
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < α by linarith)
  rw [div_eq_mul_inv]
  linarith

/-- The selector cost for one frequency. The selection test gives `hs`.
The moment estimate `hm` and user-count root `hroot` concern only the
shifted law and the chosen exponent. -/
theorem weighted {u e U M : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hf : ∀ x, 0 ≤ f x) (hα : 1 ≤ α) (hu : 0 < u) (he : 0 ≤ e)
    (hU : 0 < U) (hM : 0 ≤ M)
    (hs : ∑ x, p x * a x ≤ 1 / u + 2 * e)
    (hm : ∑ x, p x * f x ^ α ≤ M ^ α) (hroot : u ≤ U ^ α) :
    ∑ x, p x * a x * f x ≤ (1 + 2 * u * e) * U * M / u := by
  have hs' : 1 ≤ (1 / u + 2 * e) * U ^ α := by
    calc
      (1 : ℝ) = 1 / u * u := (div_mul_cancel₀ 1 hu.ne').symm
      _ ≤ (1 / u + 2 * e) * U ^ α :=
        mul_le_mul (le_add_of_nonneg_right (by positivity)) hroot hu.le (by positivity)
  have hm' : ∑ x, p x * f x ^ α ≤ (1 / u + 2 * e) * (U * M) ^ α := by
    rw [mul_pow, ← mul_assoc]
    exact hm.trans (le_mul_of_one_le_left (pow_nonneg hM _) hs')
  calc
    _ ≤ (1 / u + 2 * e) * (U * M) :=
      normalized hp ha ha1 hf hα (mul_nonneg hU.le hM) hs hm'
    _ = _ := by field_simp

end GHS25.Selector.Holder
