import SecurityProofs.Quantum.GHS5.FailureMean

/-! Rational witnesses for the advertised decimal exponents.
    Each comparison of fractional powers is reduced to an integer power
    comparison before normalization. -/
namespace Frodo.Security.SeedOnly.Wire.Bits640
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6500

private theorem split (n : ℕ) (x : ℝ) :
    (2:ℝ)^(-((n:ℝ)+x)) = (2:ℝ)^(-x) / 2^n := by
  rw [neg_add,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (n:ℝ),
    Real.rpow_natCast,div_eq_mul_inv,mul_comm]

private theorem pow_eq (k n : ℕ) (x : ℝ) (eq : x*(k:ℝ) = n) :
    ((2:ℝ)^(-x))^k = 1 / 2^n := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),neg_mul,eq,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]

theorem stat {δ : ℝ} (h : δ ≤ (2:ℝ)^(-(118.032:ℝ))) :
    Real.sqrt δ ≤ 1716/10^21 := by
  have hv : (2:ℝ)^(-(0.032:ℝ)) ≤ 9781/10000 := by
    apply le_of_pow_le_pow_left₀ (show 125 ≠ 0 by decide) (by norm_num)
    rw [pow_eq 125 4 0.032 (by norm_num)]
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,h.trans ?_⟩
  rw [show (118.032:ℝ) = (↑(118:ℕ) : ℝ) + 0.032 by norm_num,split]
  exact (div_le_div_of_nonneg_right hv (by positivity)).trans (by norm_num)

theorem union {δ : ℝ} (h : δ ≤ (2:ℝ)^32 * (2:ℝ)^(-(138.7:ℝ))) :
    Real.sqrt δ ≤ 871065/10^22 := by
  have hv : (2:ℝ)^(-(0.7:ℝ)) ≤ 615573/1000000 := by
    apply le_of_pow_le_pow_left₀ (show 10 ≠ 0 by decide) (by norm_num)
    rw [pow_eq 10 7 0.7 (by norm_num)]
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,h.trans ?_⟩
  rw [show (138.7:ℝ) = (↑(138:ℕ) : ℝ) + 0.7 by norm_num,split]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv (by positivity))
    (by positivity)).trans (by norm_num)

theorem stat_once : (786:ℝ)/10^17 ≤ (2:ℝ)^(-(46.85:ℝ)) := by
  have hv : (554:ℝ)/1000 ≤ (2:ℝ)^(-(0.85:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (show 20 ≠ 0 by decide) (by positivity)
    rw [pow_eq 20 17 0.85 (by norm_num)]
    norm_num
  rw [show (46.85:ℝ) = (↑(46:ℕ) : ℝ) + 0.85 by norm_num,split]
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right hv (by positivity))

theorem stat_many : (798:ℝ)/10^17 ≤ (2:ℝ)^(-(46.83:ℝ)) := by
  have hv : (562:ℝ)/1000 ≤ (2:ℝ)^(-(0.83:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (show 100 ≠ 0 by decide) (by positivity)
    rw [pow_eq 100 83 0.83 (by norm_num)]
    norm_num
  rw [show (46.83:ℝ) = (↑(46:ℕ) : ℝ) + 0.83 by norm_num,split]
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right hv (by positivity))

theorem union_both : (201555:ℝ)/10^16 ≤ (2:ℝ)^(-(35.53:ℝ)) := by
  have hv : (69255:ℝ)/100000 ≤ (2:ℝ)^(-(0.53:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (show 100 ≠ 0 by decide) (by positivity)
    rw [pow_eq 100 53 0.53 (by norm_num)]
    norm_num
  rw [show (35.53:ℝ) = (↑(35:ℕ) : ℝ) + 0.53 by norm_num,split]
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right hv (by positivity))

end
end Frodo.Security.SeedOnly.Wire.Bits640
