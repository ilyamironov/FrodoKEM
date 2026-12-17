import Selector.GaussianSwitch
import Selector.GaussianPrice
import Selector.ColumnPrice

/-! # From the Gaussian test gap to the classical CCA loss
The same selection multiplier applies to the fresh coefficient. The
expansion correction is added only once, after that multiplication. -/
namespace Frodo.Security.Gaussian
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

open private Frodo.Security.Figure5Matching.scale_ratio from Selector.ColumnPrice

theorem charge640 {R a t : ℝ} (hR : 1 ≤ R)
    (ha : a + 1/2^162 ≤ 1/(2:ℝ)^(138.352:ℝ)) (ht : t ≤ 1/2^162) :
    (2:ℝ)^64 * (R*a+t) ≤ R/2^(74.352:ℝ) := by
  have he : t ≤ R * (1/2^162) :=
    ht.trans (le_mul_of_one_le_left (by positivity) hR)
  calc
    _ ≤ (2:ℝ)^64 * (R * (a+1/2^162)) := by
      rw [mul_add R]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)
    _ ≤ (2:ℝ)^64 * (R * (1/2^(138.352:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hR)) (by positivity)
    _ = _ := by
      rw [mul_left_comm, Frodo.Security.Figure5Matching.scale_ratio 64 74.352 (by norm_num),
        ← mul_div_assoc, mul_one]

/-- Two rounded upper bounds, for a total decision-test budget up to 2^129. -/
def loss640 (T : ℝ) : ℝ :=
  if T ≤ 2^(128.8:ℝ) then 0.873/2^61 else 0.938/2^61

theorem budget640 {T : ℝ} (ht : 0 ≤ T) (hT : T ≤ 2^129) :
    7/2^65 + 1/2^126 + factor 1.72 0.06 (adjustedGap T) / 2^(74.352:ℝ) < loss640 T := by
  have he := adjustedGap_nonneg ht
  have hR := factor_ge_one 1.72 0.06 _ (by norm_num) (by norm_num) (by norm_num) he
  have hp := factor_pow 1.72 0.06 _ (by norm_num) (by norm_num) (by norm_num) he
  rw [show (1:ℝ) - 0.06 = 0.94 by norm_num] at hp
  unfold loss640
  split
  · next h => exact price1288 he (gap1288 ht h) hR hp.le
  · exact price129 he (gap129 ht hT) hR hp.le

theorem adjustedGap_ge {T : ℝ} (ht : 0 ≤ T) :
    T / 2^(149.8:ℝ) ≤ adjustedGap T := by
  have h₁ : 0 < 1 - aesCollision := sub_pos.mpr (aesCollision_lt.trans (by norm_num))
  have half := adjustedGap_nonneg (T:=0) le_rfl
  simp only [adjustedGap,zero_div,zero_add] at half
  apply le_trans _ (le_add_of_nonneg_right half)
  exact le_div_self (by positivity) h₁ (sub_le_self _ (by norm_num [aesCollision]))

end
end Frodo.Security.Gaussian
