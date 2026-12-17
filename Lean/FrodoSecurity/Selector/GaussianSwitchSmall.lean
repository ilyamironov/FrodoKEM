import Selector.GaussianSwitch

/-! # A one-bit selection loss at the smaller classical budget

The assumed gap here is 2^116.18 / 2^149.8 plus the stated 2^(-100)
allowance for ideal-model simulation. The numerical conclusion does not
establish a running-time bound for serving the challenge ciphertexts. -/

namespace Frodo.Security.Gaussian
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

private theorem denominator11618 : 13201657283 ≤ (2:ℝ)^(33.62:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (50:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (33.62:ℝ) * (50:ℕ) = ((1681:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (show (13201657283:ℕ)^50 ≤ 2^1681 by decide +kernel)

/-- Exact identification of the time-to-advantage ratio. -/
theorem ratio11618 :
    (2:ℝ)^(116.18:ℝ) / 2^(149.8:ℝ) = 1 / 2^(33.62:ℝ) := by
  rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    show (116.18:ℝ) - 149.8 = -33.62 by norm_num, Real.rpow_neg (by norm_num), one_div]

private theorem check_factors (k l m : ℕ) (hk : k ≠ 0) {V R : ℝ}
    (hR : 1 ≤ R) (hp : R^k = 2^32 * (1.06:ℝ)^l * V^m) (hV : 0 ≤ V)
    (hv : V ≤ (19083:ℝ) / 10000)
    (check : (2:ℕ)^32 * 53^l * 19083^m < 2^k * (50^l * 10000^m)) :
    R < 2 := by
  apply (pow_lt_pow_iff_left₀ (zero_le_one.trans hR) (by norm_num) hk).mp
  rw [hp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hV hv m) (by positivity : (0:ℝ) ≤ 2^32 * (1.06:ℝ)^l)) ?_
  rw [show (1.06:ℝ) = 53/50 by norm_num, div_pow, div_pow,
    ← mul_div_assoc ((2:ℝ)^32), div_mul_div_comm, div_lt_iff₀ (by positivity)]
  exact_mod_cast check

/-- For the eleven-unit displacement, the transfer multiplier is less than
two at the stated budget. Only the column-test gap is an input. -/
theorem factor11618 {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ (33.62:ℝ) + 1 / 2 ^ 100) :
    factor 1 0.135 e < 2 := by
  have he' := he.trans (add_le_add (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 13201657283) denominator11618) le_rfl)
  have hv : (1 + 2 * 2^32 * e) / (1 - 0.135) ≤ (19083:ℝ) / 10000 := by
    refine le_trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (by positivity))) (by norm_num)) ?_
    norm_num
  have hf := factor_ge_one 1 0.135 e le_rfl (by norm_num) (by norm_num) he0
  have hV : 0 ≤ (1 + 2 * 2^32 * e) / (1 - 0.135) :=
    div_nonneg (by positivity) (by norm_num)
  have ht : (2:ℕ)^32 * 53^1280 * 19083^2047 < 2^2048 * (50^1280 * 10000^2047) := by
    decide +kernel
  exact check_factors 2048 1280 2047 (by decide) hf
    (factor_pow 1 0.135 e le_rfl (by norm_num) (by norm_num) he0) hV hv ht

/-- A selection event in the original shifted Frodo experiment costs at
most twice the ordinary probability ceiling when the Gaussian test has the
assumed gap at the full simulated budget. -/
theorem switch11618 {K : (Fin 1280 → ℤ) → ℝ} {j : ℕ} {e : ℝ}
    (hj : j < 10) (he : 0 ≤ e)
    (hbudget : e ≤ (2:ℝ)^(116.18:ℝ) / 2^(149.8:ℝ) + 1/2^100)
    (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hord : prob 1280 K frodoMass ≤ 1/2^32)
    (hgap : |(1 - 2*1280*(110/2^21)) * prob 1280 K (shifted bin j true) +
      (110/2^21) * shiftSum 1280 K bin 11 - prob 1280 K bin| ≤ 2 * e) :
    prob 1280 K (shifted frodoMass j false) * 2^32 < 2 := by
  rw [ratio11618] at hbudget
  refine lt_of_le_of_lt ?_ (factor11618 he hbudget)
  apply switch_bound (d:=11) (c:=110) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hj he hk hk1 hord
  simpa only [Nat.cast_ofNat] using hgap

end
end Frodo.Security.Gaussian
