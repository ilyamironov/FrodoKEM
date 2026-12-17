import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Concrete cost of the one-column change of law

The inputs are upper bounds on the acceptance gap (including simulation
slack) and on the 2048th power of the selector multiplier. Integer power
comparisons certify all decimal roundings used below.
-/

namespace Frodo.Security.Gaussian
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem multiplier_lt (k l m : ℕ) (hk : k ≠ 0) {e R : ℝ} (he : 0 ≤ e) (hR : 1 ≤ R)
    (hp : R ^ k ≤ 2 ^ 32 * (1.06:ℝ) ^ l *
      ((1.72 + 2 * 2 ^ 32 * e) / 0.94) ^ m)
    (n d b : ℕ) (hd : 0 < d)
    (hv : (1.72 + 2 * 2 ^ 32 * e) / 0.94 ≤ (n:ℝ) / d)
    (check : 2 ^ 32 * 53 ^ l * n ^ m * 1000 ^ k <
      b ^ k * (50 ^ l * d ^ m)) :
    R < (b:ℝ) / 1000 := by
  refine (pow_lt_pow_iff_left₀ (zero_le_one.trans hR) (by positivity : (0:ℝ) ≤ (b:ℝ) / 1000)
    hk).mp ?_
  refine hp.trans_lt ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hv m) (by positivity : (0:ℝ) ≤ 2 ^ 32 * (1.06:ℝ) ^ l)) ?_
  rw [show (1.06:ℝ) = 53/50 by norm_num, div_pow, div_pow, div_pow,
    ← mul_div_assoc ((2:ℝ)^32), div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast check

/-- At 2^128.8 gates under the stated linear gap model. -/
theorem multiplier1288 {e R : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ 21 + 1 / 2 ^ 100) (hR : 1 ≤ R)
    (hp : R ^ 2048 ≤ 2 ^ 32 * (1.06:ℝ) ^ 1280 *
      ((1.72 + 2 * 2 ^ 32 * e) / 0.94) ^ 2047) :
    R < 4551.528 := by
  rw [show (4551.528:ℝ) = (4551528:ℕ) / 1000 by norm_num]
  refine multiplier_lt 2048 1280 2047 (by decide) he0 hR hp 4359277 1000 4551528 (by decide) ?_ (by decide +kernel)
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity)) ?_
  norm_num

private theorem pow208 : (2:ℝ)^20 * (174110112/100000000) ≤ (2:ℝ)^(20.8:ℝ) := by
  rw [show (20.8:ℝ) = ((20:ℕ):ℝ) + 0.8 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (0.8:ℝ) * (5:ℕ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- At 2^129 gates under the stated linear gap model. -/
theorem multiplier129 {e R : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ (20.8:ℝ) + 1 / 2 ^ 100) (hR : 1 ≤ R)
    (hp : R ^ 2048 ≤ 2 ^ 32 * (1.06:ℝ) ^ 1280 *
      ((1.72 + 2 * 2 ^ 32 * e) / 0.94) ^ 2047) :
    R < 5227.694 := by
  rw [show (5227.694:ℝ) = (5227694:ℕ) / 1000 by norm_num]
  refine multiplier_lt 2048 1280 2047 (by decide) he0 hR hp 50072218 10000 5227694 (by decide) ?_ (by decide +kernel)
  have he' := he.trans (add_le_add (one_div_le_one_div_of_le (by positivity) pow208) le_rfl)
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (by positivity))) (by positivity)) ?_
  norm_num

private theorem pow74352 :
    (2:ℝ)^74 * (12763/10000) ≤ (2:ℝ)^(74.352:ℝ) := by
  rw [show (74.352:ℝ) = ((74:ℕ):ℝ) + 0.352 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (125:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (0.352:ℝ) * (125:ℕ) = ((44:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast (show (12763:ℕ)^125 ≤ 2^44 * 10000^125 by decide +kernel)

private theorem charge {R B : ℝ} (hR : R < B) (hB : 0 ≤ B) :
    7 / 2 ^ 65 + 1 / 2 ^ 126 + R / 2 ^ (74.352:ℝ) <
    7 / 2 ^ 65 + 1 / 2 ^ 126 + B / (2 ^ 74 * (12763/10000)) := by
  apply add_lt_add_right
  exact lt_of_lt_of_le (div_lt_div_of_pos_right hR (by positivity))
    (div_le_div_of_nonneg_left hB (by positivity) pow74352)

theorem price1288 {e R : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ 21 + 1 / 2 ^ 100) (hR : 1 ≤ R)
    (hp : R ^ 2048 ≤ 2 ^ 32 * (1.06:ℝ) ^ 1280 *
      ((1.72 + 2 * 2 ^ 32 * e) / 0.94) ^ 2047) :
    7 / 2 ^ 65 + 1 / 2 ^ 126 + R / 2 ^ (74.352:ℝ) < (0.873:ℝ) / 2^61 := by
  exact lt_trans (charge (multiplier1288 he0 he hR hp) (by norm_num)) (by norm_num)

theorem price129 {e R : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ (20.8:ℝ) + 1 / 2 ^ 100) (hR : 1 ≤ R)
    (hp : R ^ 2048 ≤ 2 ^ 32 * (1.06:ℝ) ^ 1280 *
      ((1.72 + 2 * 2 ^ 32 * e) / 0.94) ^ 2047) :
    7 / 2 ^ 65 + 1 / 2 ^ 126 + R / 2 ^ (74.352:ℝ) < (0.938:ℝ) / 2^61 := by
  exact lt_trans (charge (multiplier129 he0 he hR hp) (by norm_num)) (by norm_num)

/-- Birthday bound for the 51,200 distinct AES inputs of a Frodo-640
matrix under the ideal permutation model. -/
def aesCollision : ℝ := 51200 * 51199 / 2 / 2^128

@[irreducible] private def tie (n : ℕ) : ℝ :=
  2^128 * (2^256 * (2^256 - 1) / 2) * (9288/65536)^n

/-- Union over all public matrix seeds and unordered pairs of different
encryption seeds. The bound uses the largest atom of the exact error law
in each of the 5,120 positions in the first ciphertext block. -/
def cacheAmbiguity : ℝ := tie 5120

/-- Upper bound to use when the DLWE gap is at most T divided by 2^149.8
and the simulation incurs the two losses just described. The arithmetic
does not by itself supply the hardness or simulation hypotheses. -/
def adjustedGap (T : ℝ) : ℝ :=
  (T / 2^(149.8:ℝ)) / (1 - aesCollision) + 2 * cacheAmbiguity

theorem aesCollision_lt : aesCollision < 1 / 2^97 := by
  norm_num [aesCollision]

@[irreducible] private def inversePow (m : ℕ) : ℝ := 1 / 2^m

private theorem inv_le (m : ℕ) (hm : 110 ≤ m) : inversePow m ≤ 1 / 2^110 := by
  unfold inversePow
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)

private theorem cache_lt (n m : ℕ) (hn : 0 < n) (hm : 639 + m = 2 * n) :
    tie n < inversePow m := by
  unfold tie inversePow
  calc
    _ < (2:ℝ)^639 * (1 / 2^2)^n := by
      apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      · rw [show (2:ℝ)^639 = 2^128 * (2^256 * 2^256 / 2) by
          rw [← pow_add, ← mul_div_assoc, ← pow_add, eq_div_iff (by norm_num : (2:ℝ) ≠ 0),
            ← pow_succ]]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
          (by positivity)) (by positivity)
      · exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'
      · positivity
      · positivity
    _ = 1 / 2^m := by
      rw [div_pow, one_pow, ← pow_mul, ← hm, pow_add]
      field_simp

private theorem cacheAmbiguity_lt : tie 5120 < inversePow 9601 :=
  cache_lt 5120 9601 (by decide +kernel) (by decide +kernel)

theorem adjustedGap_nonneg {T : ℝ} (ht : 0 ≤ T) : 0 ≤ adjustedGap T := by
  have h₁ : 0 < 1 - aesCollision := sub_pos.mpr (aesCollision_lt.trans (by norm_num))
  have h₂ : 0 ≤ cacheAmbiguity := by
    have h : (0:ℝ) ≤ 2^256 - 1 := by norm_num
    unfold cacheAmbiguity tie
    positivity
  unfold adjustedGap
  positivity

private theorem gap_arithmetic {T : ℝ} (ht : 0 ≤ T) (cap : T / 2^(149.8:ℝ) ≤ 1 / 2^19) :
    adjustedGap T ≤ T / 2^(149.8:ℝ) + 1 / 2^100 := by
  have ha : 0 < (1:ℝ) - 1 / 2^97 := by norm_num
  have h₁ := div_le_div_of_nonneg_left
    (show 0 ≤ T / 2^(149.8:ℝ) by positivity) ha (sub_le_sub_left aesCollision_lt.le 1)
  have h₂ : cacheAmbiguity ≤ 1 / 2^110 :=
    cacheAmbiguity_lt.le.trans (inv_le 9601 (by decide))
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ ha]
  linarith only [cap]

theorem gap1288 {T : ℝ} (ht : 0 ≤ T) (hT : T ≤ 2^(128.8:ℝ)) :
    adjustedGap T ≤ 1 / 2^21 + 1 / 2^100 := by
  have h : T / 2^(149.8:ℝ) ≤ 1 / 2^21 := by
    apply (div_le_div_of_nonneg_right hT (by positivity : 0 ≤ (2:ℝ)^(149.8:ℝ))).trans
    rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      show (128.8:ℝ) - 149.8 = -((21:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, one_div]
  exact (gap_arithmetic ht (h.trans (by norm_num))).trans (add_le_add h le_rfl)

theorem gap129 {T : ℝ} (ht : 0 ≤ T) (hT : T ≤ 2^129) :
    adjustedGap T ≤ 1 / 2^(20.8:ℝ) + 1 / 2^100 := by
  have h : T / 2^(149.8:ℝ) ≤ 1 / 2^(20.8:ℝ) := by
    apply (div_le_div_of_nonneg_right hT (by positivity : 0 ≤ (2:ℝ)^(149.8:ℝ))).trans
    rw [← Real.rpow_natCast (2:ℝ) 129, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      show ((129:ℕ):ℝ) - 149.8 = -(20.8:ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), one_div]
  have hh : (1:ℝ) / 2^(20.8:ℝ) ≤ 1 / 2^19 :=
    (one_div_le_one_div_of_le (by positivity) pow208).trans (by norm_num)
  exact (gap_arithmetic ht (h.trans hh)).trans (add_le_add h le_rfl)

end
end Frodo.Security.Gaussian
