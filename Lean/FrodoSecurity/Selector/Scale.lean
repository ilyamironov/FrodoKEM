import Selector.Price
import SecurityProofs.Quantum.GHS5.FailurePrice

/-! The selector gap occurs once, outside the rewind amplification. -/
namespace Frodo.Security.GHS5
open GHS25.Selector.SeedPrefix

theorem failurePrice_scale (g d : ℕ) (x y ε T a : ℝ) (ha : 1 ≤ a) (hy : y ≤ a*x) :
    failurePrice g d y ε T ≤ a * failurePrice g d x ε T := by
  have h : 0 ≤ a := by linarith
  have h1 : 1 ≤ Real.sqrt a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
  have h2 := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_mul h] at h2
  let D := (d : ℝ) * (2 * Real.sqrt ε + 2 * Real.sqrt (T*ε))
  let C := (g : ℝ) * (2 * Real.sqrt 2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hp : C * Real.sqrt y + D ≤ Real.sqrt a * (C * Real.sqrt x + D) := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 hc, mul_le_mul_of_nonneg_right h1 hd]
  have sq := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow, Real.sq_sqrt h] at sq
  simpa only [failurePrice, C, D, mul_assoc] using sq

theorem selector_price_scale (g d u I R qXOF : ℕ) (ε T B δ₁ e δstar : ℝ)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hu : 1 ≤ u) :
    failurePrice g d (GHS25.Selector.SeedPrefix.price u I R qXOF B δ₁ e δstar) ε T ≤
      (1 + 2*u*e) * failurePrice g d (GHS25.Selector.SeedPrefix.price u I R qXOF B δ₁ 0 δstar) ε T := by
  have hu' : 0 ≤ (u : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hu)
  have a : 0 ≤ 2*(u : ℝ)*e := by positivity
  apply failurePrice_scale _ _ _ _ _ _ _ (by linarith)
  unfold GHS25.Selector.SeedPrefix.price
  simp only [mul_zero, add_zero, one_mul]
  rw [mul_add (1+2*(u : ℝ)*e), mul_add (1+2*(u : ℝ)*e)]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · apply le_mul_of_one_le_left <;> first | positivity | linarith
  · apply le_mul_of_one_le_left <;> first | positivity | linarith

end Frodo.Security.GHS5
