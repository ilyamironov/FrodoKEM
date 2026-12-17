import Selector.GaussianBinsTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Finite mass bounds for the rounded normal law

Here `prec = 25/392 = 1 / (2 · 2.8²)`. We retain the full integer law,
integrating the normalized density on each rounding interval.
-/

namespace Frodo.Security.Gaussian
open MeasureTheory Real BinCheck
noncomputable section
set_option maxHeartbeats 800000

def bin (k : ℤ) : ℝ :=
  √(prec / π) * ∫ x in (k:ℝ)-1/2..(k:ℝ)+1/2, exp (-prec * x^2)

lemma bin_nonneg (k : ℤ) : 0 ≤ bin k :=
  mul_nonneg (Real.sqrt_nonneg _)
    (intervalIntegral.integral_nonneg_of_forall (by linarith) (fun x => (Real.exp_pos _).le))

lemma bin_hasSum : HasSum bin 1 := by
  have hp : 0 < prec := by norm_num [prec]
  have h := ((integrable_exp_neg_mul_sq hp).hasSum_intervalIntegral (-1/2)).mul_left (√(prec/π))
  rw [integral_gaussian, ← Real.sqrt_mul (by positivity),
    show prec/π * (π/prec) = 1 by field_simp, Real.sqrt_one] at h
  convert! h using 1
  ext k
  unfold bin
  rw [show (-1:ℝ)/2+k+1 = k+1/2 by ring, show (-1:ℝ)/2+k = k-1/2 by ring]

lemma bin_neg (k : ℤ) : bin (-k) = bin k := by
  unfold bin
  rw [Int.cast_neg, show -(k:ℝ)-1/2 = -((k:ℝ)+1/2) by ring,
      show -(k:ℝ)+1/2 = -((k:ℝ)-1/2) by ring, ← intervalIntegral.integral_comp_neg]
  simp only [neg_sq]

lemma bin_natAbs (k : ℤ) : bin (k.natAbs : ℤ) = bin k := by
  rcases le_total 0 k with h | h
  · rw [Int.natCast_natAbs, abs_of_nonneg h]
  · rw [Int.natCast_natAbs, abs_of_nonpos h, bin_neg]

namespace BinCheck

lemma norm_lo : (scaleLo:ℝ)/2^80 ≤ √(prec/π) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ pi_pos]
  apply le_trans (mul_le_mul_of_nonneg_left pi_lt_d20.le (by positivity))
  norm_num [prec, scaleLo]

lemma norm_hi : √(prec/π) ≤ (scaleHi:ℝ)/2^80 := by
  rw [Real.sqrt_le_iff, div_le_iff₀ pi_pos]
  refine ⟨by positivity, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left pi_gt_d20.le (by positivity))
  norm_num [prec, scaleHi]

lemma exactLo (l s d p m : ℕ) (a : ℝ) (hd : 0 < (d:ℝ))
    (ha : 2*(d:ℝ)*a = (p:ℝ)-m) (h : l * (2*d) + s*m ≤ s*p) :
    (l:ℝ)/2^80 ≤ (s:ℝ)/2^80*a := by
  have h' : (l:ℝ)*(2*d) + s*m ≤ (s:ℝ)*p := by exact_mod_cast h
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < 2*(d:ℝ) by positivity)).mp
  linear_combination h' - (s:ℝ) * ha

lemma exactHi (l s d p m : ℕ) (a : ℝ) (hd : 0 < (d:ℝ))
    (ha : 2*(d:ℝ)*a = (p:ℝ)-m) (h : s*p ≤ l * (2*d) + s*m) :
    (s:ℝ)/2^80*a ≤ (l:ℝ)/2^80 := by
  have h' : (s:ℝ)*p ≤ (l:ℝ)*(2*d) + s*m := by exact_mod_cast h
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < 2*(d:ℝ) by positivity)).mp
  linear_combination h' + (s:ℝ) * ha

lemma poly_le (x : ℝ) : poly 109 (-prec * x^2) ≤ exp (-prec * x^2) := by
  have h := poly_err 109 (-prec*x^2) (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num [prec]) (sq_nonneg _))
  rw [neg_one_pow, ite_eq_right (by decide)] at h
  linarith

lemma le_poly (x : ℝ) : exp (-prec * x^2) ≤ poly 110 (-prec * x^2) := by
  have h := poly_err 110 (-prec*x^2) (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num [prec]) (sq_nonneg _))
  rw [neg_one_pow, ite_eq_left (by decide)] at h
  linarith

lemma bin_bounds (k : ℕ) (hk : k ≤ 16) :
    (lo k:ℝ)/2^80 ≤ bin k ∧ bin k ≤ (hi k:ℝ)/2^80 := by
  have h := checks ⟨k, by omega⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 ≤ ∫ x in (k:ℝ)-1/2..(k:ℝ)+1/2, exp (-prec*x^2) :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => (Real.exp_pos _).le)
  unfold bin
  rw [Int.cast_natCast]
  constructor
  · refine (exactLo _ _ _ _ _ _ (den_pos _) (integral_poly k 109) h.1).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right norm_lo hpos)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on (by linarith)
      (by apply Continuous.intervalIntegrable; unfold poly; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (fun x _ => poly_le x)
  · refine le_trans (mul_le_mul_of_nonneg_right norm_hi hpos) ?_
    refine le_trans ?_ (exactHi _ _ _ _ _ _ (den_pos _) (integral_poly k 110) h.2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on (by linarith)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold poly; fun_prop)
      (fun x _ => le_poly x)

end BinCheck

theorem binLo (k : ℤ) (hk : k.natAbs ≤ 16) : (lo k.natAbs:ℝ)/2^80 ≤ bin k :=
  (bin_bounds k.natAbs hk).1.trans_eq (bin_natAbs k)

theorem binHi (k : ℤ) (hk : k.natAbs ≤ 16) : bin k ≤ (hi k.natAbs:ℝ)/2^80 :=
  (bin_natAbs k).symm.trans_le (bin_bounds k.natAbs hk).2

end
end Frodo.Security.Gaussian
