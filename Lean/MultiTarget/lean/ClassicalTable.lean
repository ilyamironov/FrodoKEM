import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Arithmetic of the two classical columns on page 7. Each input is an *upper
bound* on the selector's failure probability. The proof does not estimate
that probability, assume a seeded/uniform DLWE equivalence, or infer a time
bound. Both of the single-user columns use the same statistical premise.
-/
namespace Frodo.Security.ClassicalTable
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-- Equation (2) with q_G = q_F = q_D = 2^64. Use the actual pair counts. -/
def loss (ℓ u c : ℕ) (f : ℝ) : ℝ :=
  let M := (2:ℝ)^ℓ
  let τ := 1 + ((u*c).choose 2 : ℝ) / M^2
  2^64 * f + ((3 * 2^64 + 3) * τ + (u.choose 2 : ℝ)) / M

/-- b bits for the selector input suffice for x bits of additive loss. -/
def Cell (ℓ u c : ℕ) (b x : ℝ) : Prop :=
  ∀ C P f : ℝ, f ≤ (2:ℝ)^(-b) → C ≤ P + loss ℓ u c f → C ≤ P + (2:ℝ)^(-x)

private theorem frac (b : ℝ) (k d i : ℕ) (h : ((k:ℝ)-b)*d = -(i:ℝ)) :
    ((2:ℝ)^((k:ℝ)-b))^d = 1/2^i := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), h,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, one_div]

private theorem split (b : ℝ) (k : ℕ) :
    (2:ℝ)^(-b) = (2:ℝ)^((k:ℝ)-b) / 2^k := by
  rw [← Real.rpow_sub_natCast (by norm_num : (2:ℝ) ≠ 0), sub_right_comm, sub_self, zero_sub]

/-- Scale out integer powers first. The rational endpoints r and s are
certificates only: Lean checks their directions by raising to natural powers. -/
private theorem certify {ℓ u c : ℕ} {b x : ℝ} (k d i j e a : ℕ) (r s : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hr : 0 ≤ r)
    (hb : ((k:ℝ)-b)*d = -(i:ℝ)) (hx : ((j:ℝ)-x)*e = -(a:ℝ))
    (up : 1/(2:ℝ)^i ≤ r^d) (lo : s^e ≤ 1/(2:ℝ)^a)
    (cost : loss ℓ u c (r/2^k) ≤ s/2^j) : Cell ℓ u c b x := by
  have high := le_of_pow_le_pow_left₀ hd hr ((frac b k d i hb).le.trans up)
  have low := le_of_pow_le_pow_left₀ he (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
    (lo.trans_eq (frac x j e a hx).symm)
  intro C P f hf hC
  rw [split b k] at hf
  rw [split x j]
  refine hC.trans (add_le_add le_rfl (le_trans ?_ (cost.trans (div_le_div_of_nonneg_right low (by positivity)))))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (hf.trans (div_le_div_of_nonneg_right high (by positivity))) (by positivity)) le_rfl

/-- The single-user input applies for either displayed cap. -/
def Single (ℓ : ℕ) (b x : ℝ) := Cell ℓ 1 1 b x ∧ Cell ℓ 1 (2^64) b x

theorem single640 : Single 128 138.7 62.41 := by
  constructor <;> apply certify 138 10 7 62 100 41 (61560/100000) (75260/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem statistical640 : Cell 128 (2^32) (2^64) 118.032 54.02 := by
  apply certify 118 125 4 54 50 1 (97810/100000) (98620/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem publicChoice640 : Cell 128 (2^32) (2^64) 137.35 62.19 := by
  apply certify 137 20 7 62 100 19 (78462/100000) (87658/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem single976 : Single 192 199.6 126.41 := by
  constructor <;> apply certify 199 5 3 126 100 41 (65980/100000) (75260/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem statistical976 : Cell 192 (2^32) (2^64) 175.928 111.92 := by
  apply certify 175 125 116 111 25 23 (52565/100000) (52845/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem publicChoice976 : Cell 192 (2^32) (2^64) 198.27 126.18 := by
  apply certify 198 100 27 126 50 9 (82935/100000) (88265/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem single1344 : Single 256 252.5 188.16 := by
  constructor <;> apply certify 252 2 1 188 25 4 (70715/100000) (89500/100000) <;>
    norm_num [loss, Nat.choose_two_right]

-- The 0.399 fractional part requires a denominator of 1000.
set_option exponentiation.threshold 1100 in
theorem statistical1344 : Cell 256 (2^32) (2^64) 227.399 163.39 := by
  apply certify 227 1000 399 163 100 39 (75845/100000) (76310/100000) <;>
    norm_num [loss, Nat.choose_two_right]

theorem publicChoice1344 : Cell 256 (2^32) (2^64) 250.14 186.05 := by
  apply certify 250 50 7 186 20 1 (90755/100000) (96590/100000) <;>
    norm_num [loss, Nat.choose_two_right]

/-- Compose a public-choice cell with (4), leaving the selector reduction
and the numerical certificate for its two contributions explicit. The
factor 1 + 2u·gap applies *only* to independent noise. -/
theorem Cell.of_public_selection {ℓ : ℕ} {b x : ℝ} (cell : Cell ℓ (2^32) (2^64) b x)
    {C P f correction indep gap : ℝ}
    (cca : C ≤ P + loss ℓ (2^32) (2^64) f)
    (transfer : f ≤ correction + (1 + 2 * 2^32 * gap) * indep)
    (nonneg : 0 ≤ indep) (hard : gap ≤ 1/2^33)
    (numerics : correction + 2 * indep ≤ (2:ℝ)^(-b)) : C ≤ P + (2:ℝ)^(-x) := by
  have factor : 1 + 2 * 2^32 * gap ≤ 2 := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hard (by positivity))) ?_
    norm_num
  exact cell C P f (transfer.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right factor nonneg)).trans numerics)) cca

end
end Frodo.Security.ClassicalTable
