import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separating a selector gap from the cost of shared expansion

Here x is the fresh rate bound, y is that bound plus the table corrections
and a is the nonnegative multiplier of x due to the decision gap.
The lemma is purely algebraic and uses no cryptographic hypotheses. -/

namespace Price

noncomputable def Phi (c d t : ℝ) : ℝ := (c * Real.sqrt t + d)^2

theorem selector_price {a c d x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    Phi c d (y + a*x) ≤ Phi c d y + a * Phi c d x := by
  have hy : 0 ≤ y := hx.trans hxy
  have hp : x ≤ Real.sqrt y * Real.sqrt x := by
    calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg x)
  have hs : Real.sqrt (y + a*x) ≤ Real.sqrt y + a/2 * Real.sqrt x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hy, mul_le_mul_of_nonneg_left hp ha,
      sq_nonneg (a/2 * Real.sqrt x)]
  have expand (t : ℝ) (ht : 0 ≤ t) :
      Phi c d t = c^2*t + 2*c*d*Real.sqrt t + d^2 := by
    unfold Phi
    rw [add_sq, mul_pow, Real.sq_sqrt ht]
    ring
  rw [expand _ (by positivity), expand y hy, expand x hx]
  have hcross := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*c*d by positivity)
  nlinarith only [hcross, show 0 ≤ a*c*d*Real.sqrt x by positivity,
    show 0 ≤ a*d^2 by positivity]

end Price
