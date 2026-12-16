import Selector.Frodo

/-! Standard Frodo-640. Keep the absolute acceptance gap symbolic.
The numerical corollary uses a weaker threshold than the separate
plain/shifted test bound and includes both table corrections. -/
namespace Frodo.Security.Figure5Matching
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 800000

private theorem scale_ratio (b : ℕ) (k : ℝ)
    (hk : 138.352 - (b:ℝ) = k) :
    (2:ℝ)^b * (1 / 2^(138.352:ℝ)) = 1 / 2^k := by
  rw [← mul_div_assoc, mul_one, ← Real.rpow_natCast (2:ℝ) b,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), ← hk, one_div,
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), neg_sub]

/-- Initial coefficient a, expansion corrections t, absolute gap e. -/
theorem column_charge {a t e : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (h : a + t ≤ 1/(2:ℝ)^(138.352:ℝ)) :
    (2:ℝ)^64 * ((1 + 2 * 2^32 * e) * a + t) ≤
      1/2^(74.352:ℝ) + e/2^(41.352:ℝ) := by
  have ha := le_trans (le_add_of_nonneg_right ht (a:=a)) h
  calc
    _ = 2^64 * (a+t) + e * (2^97 * a) := by ring
    _ ≤ 2^64 * (1/2^(138.352:ℝ)) + e * (2^97 * (1/2^(138.352:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) he)
    _ = _ := by rw [scale_ratio 64 74.352 (by norm_num), scale_ratio 97 41.352 (by norm_num),
      ← mul_div_assoc, mul_one]

def columnLoss (e : ℝ) : ℝ :=
  (9:ℝ)/2^65 + 1/2^126 + (1/2^(74.352:ℝ) + e/2^(41.352:ℝ))

private theorem round_up :
    (18445:ℝ)/16384 ≤ (2:ℝ)^(0.171:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (1000:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.171:ℝ) * (1000:ℕ) = ((171:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_pow,
      div_le_iff₀ (by positivity)]
  have chk : (18445:ℕ)^1000 ≤ 2^171 * 16384^1000 := by decide +kernel
  exact_mod_cast chk

theorem columnLoss_le {e : ℝ} (he : e ≤ 1/2^32) :
    columnLoss e ≤ 1/2^(61.829:ℝ) := by
  have a : 1/(2:ℝ)^(74.352:ℝ) ≤ 1/2^74 := by
    rw [← Real.rpow_natCast (2:ℝ) 74]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have b : e/(2:ℝ)^(41.352:ℝ) ≤ (1/2^32)/2^41 := by
    refine le_trans (div_le_div_of_nonneg_right he (by positivity)) ?_
    rw [← Real.rpow_natCast (2:ℝ) 41]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  unfold columnLoss
  refine le_trans (add_le_add le_rfl (add_le_add a b)) ?_
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^62 by positivity)
  rw [← mul_div_assoc, mul_one, ← Real.rpow_natCast (2:ℝ) 62,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    show ((62:ℕ):ℝ) - 61.829 = 0.171 by norm_num]
  exact le_trans (by norm_num) round_up

end
end Frodo.Security.Figure5Matching
