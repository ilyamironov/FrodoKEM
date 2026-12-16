import Selector.CertParams
import Selector.Frodo

/-! The nineteen Fourier frequencies closest to zero are charged separately.
A common upper bound for every other frequency is counted 2048 times.
The final comparison clears all denominators before checking integers. -/
namespace Frodo.Security.Figure5Matching.Cert640
open Finset

def distFreq (j : Fin grid) : ℕ := min j.val (2048 - j.val)

private def peakNum (p : ℕ) (a n : ℕ → ℕ) (d : ℕ) : ℕ :=
  a d * (p * n d ^ 1280)

private def totalNum (q : ℕ) (a n : ℕ → ℕ) : ℕ :=
  let p := peakNum q a n
  (p 0 + 2 * (p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9)) +
    grid * (2 * (2^32 * 1036000000^1280)) * scale^2

/-- Clear denominators for the target (b/d)·2^(-k). -/
private def checked (p k d b : ℕ) (a n : ℕ → ℕ) : Bool :=
  decide (64 * 1000000^4096 * 2045811 * totalNum p a n * 2^k * d ≤
    1045811^4096 * grid * 45811 * scale^1282 * b)

/-- The multiplier 1.27633 slightly exceeds 2^0.352. Reserve the
resulting margin for the shared expansion corrections. -/
def totalOK (a n : ℕ → ℕ) : Bool :=
  checked 1052560385 138 1276330000 1000000000 a n

/-- The second-moment estimate uses the square root of the user count. -/
def statOK (a n : ℕ → ℕ) : Bool :=
  checked (2^16*scale) 113 100 99 a n

private theorem power_bound {a b c k : ℕ} (hb : 0 < b) (h : c * b^k ≤ a^k) :
    (c : ℝ) ≤ ((a:ℝ)/b)^k := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem prefactor : ((2^32 : ℕ):ℝ) ≤ ((1052560385:ℝ)/scale)^433 := by
  exact power_bound (a:=1052560385) (b:=scale) (by decide) (by decide +kernel)

private theorem low_sum (f : ℕ → ℝ) :
    (∑ j : Fin grid, if distFreq j < 10 then f (distFreq j) else 0) =
      f 0 + 2 * (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9) := by
  let t := fun i : ℕ => if min i (2048-i) < 10 then f (min i (2048-i)) else 0
  have first : ∑ i ∈ range 10, t i = ∑ i ∈ range 10, f i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold t
    rw [min_eq_left (by omega), ite_eq_left hi]
  have middle : ∑ i ∈ range 2029, t (10+i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    exact ite_eq_right (by omega)
  have last : ∑ i ∈ range 9, t (10+2029+i) = ∑ i ∈ range 9, f (9-i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold t
    rw [show min (10+2029+i) (2048-(10+2029+i)) = 9-i by omega, ite_eq_left (by omega)]
  change (∑ j : Fin grid, t j.val) = _
  rw [Fin.sum_univ_eq_sum_range t, show grid = 10+2029+9 by rfl,
    sum_range_add, sum_range_add, first, middle, last]
  norm_num [sum_range_succ]
  ring

private theorem peak_ratio (p : ℕ) (a n : ℕ → ℕ) (d : ℕ) :
    ((a d:ℝ)/scale) * (((p:ℝ)/scale) * ((n d:ℝ)/scale)^1280) =
      (peakNum p a n d:ℝ) / (scale:ℝ)^1282 := by
  simp only [peakNum, Nat.cast_mul, Nat.cast_pow]
  rw [div_pow, div_mul_div_comm, div_mul_div_comm, ← pow_succ', ← pow_succ']

private theorem tail_ratio (s g : ℕ) (hs : 0 < s) :
    (g:ℝ) * (2*(2^32*((1036000000:ℝ)/s)^1280)) =
      ((g*(2*(2^32*1036000000^1280))*s^2:ℕ):ℝ) / (s:ℝ)^1282 := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  rw [show 1282 = 1280 + 2 by rfl, pow_add]
  exact (mul_div_mul_right _ _ (by positivity : (s:ℝ)^2 ≠ 0)).symm

private theorem weighted_sum (p : ℕ) (a n : ℕ → ℕ) (w : Fin grid → ℝ)
    (low : ∀ j : Fin grid, distFreq j < 10 → w j ≤ ((a (distFreq j):ℝ)/scale) *
      (((p:ℝ)/scale) * ((n (distFreq j):ℝ)/scale)^1280))
    (high : ∀ j : Fin grid, 10 ≤ distFreq j → w j ≤
      (2:ℝ)*(2^32*((1036000000:ℝ)/scale)^1280)) :
    ∑ j, w j ≤ (totalNum p a n:ℝ) / (scale:ℝ)^1282 := by
  let f := fun d => (peakNum p a n d:ℝ) / (scale:ℝ)^1282
  let t := (2:ℝ)*(2^32*((1036000000:ℝ)/scale)^1280)
  have h : ∀ j, w j ≤ (if distFreq j < 10 then f (distFreq j) else 0) + t := by
    intro j
    split
    · rename_i h
      exact le_add_of_le_of_nonneg ((low j h).trans_eq (peak_ratio p a n _))
        (by unfold t; positivity)
    · rename_i h
      rw [zero_add]
      exact high j (le_of_not_gt h)
  apply (sum_le_sum (fun j _ => h j)).trans_eq
  rw [sum_add_distrib, low_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold t
  rw [tail_ratio scale grid (by decide)]
  unfold f
  simp only [totalNum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← add_div, ← mul_div_assoc]

private theorem ratio_le {x y z s m g d b : ℝ} (hz : 0 < z) (hg : 0 < g)
    (hs : 0 < s) (hm : 0 < m) (hd : 0 < d)
    (h : 64 * y * 2045811 * x * m * d ≤ z * g * 45811 * s * b) :
    64 * (y / z * (2045811 / 1000000) / (g * (45811 / 1000000)) * (x/s)) ≤
      b/d/m := by
  field_simp
  linarith only [h]

/-- Rational upper bound for the fractional part of the power of two,
checked by raising to the 125th power. -/
private theorem round_up :
    (2:ℝ)^(138.352:ℝ) ≤ (2:ℝ)^138 * (1276328769/1000000000) := by
  rw [show (138.352:ℝ) = ((138:ℕ):ℝ) + 0.352 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (125:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (0.352:ℝ) * (125:ℕ) = ((44:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h := power_bound (a:=1276328769) (b:=1000000000) (c:=2^44) (k:=125)
    (by decide) (by decide +kernel)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private theorem from_check (p k d b : ℕ) (hd : 0 < d) (a n : ℕ → ℕ) (w : Fin grid → ℝ)
    (low : ∀ j : Fin grid, distFreq j < 10 → w j ≤ ((a (distFreq j):ℝ)/scale) *
      (((p:ℝ)/scale) * ((n (distFreq j):ℝ)/scale)^1280))
    (high : ∀ j : Fin grid, 10 ≤ distFreq j → w j ≤
      (2:ℝ)*(2^32*((1036000000:ℝ)/scale)^1280))
    (ok : checked p k d b a n = true) :
    64 * (tilt^(-(4096:ℤ)) * (tilt + 1) / ((grid:ℝ)*(tilt-1)) * ∑ j, w j) ≤
      (b:ℝ)/d/2^k := by
  have ht : 1 < tilt := by norm_num [tilt]
  have ht' : 0 < tilt := zero_lt_one.trans ht
  have pos : 0 < tilt - 1 := sub_pos.mpr ht
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (weighted_sum p a n w low high) (by positivity)) (by norm_num)) ?_
  rw [zpow_neg, show tilt^(4096:ℤ) = tilt^(4096:ℕ) from zpow_natCast _ 4096,
    show tilt + 1 = 2045811 / 1000000 by norm_num [tilt],
    show tilt - 1 = 45811 / 1000000 by norm_num [tilt]]
  unfold tilt
  rw [div_pow, inv_div]
  apply ratio_le (by positivity) (by norm_num [grid]) (by unfold scale; positivity)
    (by positivity) (by positivity)
  unfold checked at ok
  have ok' := of_decide_eq_true ok
  exact_mod_cast ok'

theorem aggregate (a n : ℕ → ℕ) (w : Fin grid → ℝ)
    (low : ∀ j : Fin grid, distFreq j < 10 → w j ≤ ((a (distFreq j):ℝ)/scale) *
      (((1052560385:ℝ)/scale) * ((n (distFreq j):ℝ)/scale)^1280))
    (high : ∀ j : Fin grid, 10 ≤ distFreq j → w j ≤
      (2:ℝ)*(2^32*((1036000000:ℝ)/scale)^1280))
    (ok : totalOK a n = true) :
    64 * (tilt^(-(4096:ℤ)) * (tilt + 1) / ((grid:ℝ)*(tilt-1)) * ∑ j, w j) + 1/2^162 ≤
      1/(2:ℝ)^(138.352:ℝ) := by
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) round_up)
  have h := from_check 1052560385 138 1276330000 1000000000 (by decide) a n w
    (by simpa only [Nat.cast_ofNat] using low) high ok
  exact le_trans (add_le_add h le_rfl) (by norm_num)

theorem statAggregate (a n : ℕ → ℕ) (w : Fin grid → ℝ)
    (low : ∀ j : Fin grid, distFreq j < 10 → w j ≤ ((a (distFreq j):ℝ)/scale) *
      ((2:ℝ)^16 * ((n (distFreq j):ℝ)/scale)^1280))
    (high : ∀ j : Fin grid, 10 ≤ distFreq j → w j ≤
      (2:ℝ)*(2^32*((1036000000:ℝ)/scale)^1280))
    (ok : statOK a n = true) :
    64 * (tilt^(-(4096:ℤ)) * (tilt + 1) / ((grid:ℝ)*(tilt-1)) * ∑ j, w j) ≤
      (99:ℝ)/100/2^113 := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have h := from_check (2^16*scale) 113 100 99 (by decide) a n w
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hs.ne']
      using low) high ok
  simpa only [Nat.cast_ofNat] using h

end Frodo.Security.Figure5Matching.Cert640
