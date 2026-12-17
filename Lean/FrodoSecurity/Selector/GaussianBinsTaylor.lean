import Selector.GaussianBinsCheck
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Polynomial enclosures for the rounded Gaussian density
The even and odd Taylor polynomials bound the exponential at every nonpositive
argument. We integrate the polynomials on a unit bin and identify their values
with the integer recurrences from `GaussianBinsCheck`.
-/

namespace Frodo.Security.Gaussian.BinCheck
open Real MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def poly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), x^i / i.factorial

lemma poly_zero (x : ℝ) : poly 0 x = 1 := by simp [poly]

lemma poly_succ (n : ℕ) (x : ℝ) :
    poly (n+1) x = poly n x + x^(n+1) / (n+1).factorial := by
  simp only [poly, Finset.sum_range_succ]

lemma poly_at_zero (n : ℕ) : poly n 0 = 1 := by
  induction n with
  | zero => simp [poly_zero]
  | succ n ih => simp [poly_succ, ih]

lemma poly_deriv (n : ℕ) (x : ℝ) : HasDerivAt (poly (n+1)) (poly n x) x := by
  have step (m : ℕ) :
      HasDerivAt (fun y : ℝ => y^(m+1) / (m+1).factorial) (x^m / m.factorial) x := by
    convert! (hasDerivAt_pow (m+1) x).div_const ((m+1).factorial : ℝ) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
  induction n with
  | zero =>
    have h := (hasDerivAt_const x (1 : ℝ)).add (step 0)
    rw [funext (poly_succ 0), poly_zero x]
    simp only [poly_zero]
    simpa only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using! h
  | succ n ih =>
    have h := ih.add (step (n+1))
    rw [funext (poly_succ (n+1)), poly_succ n x]
    exact h

lemma poly_err (n : ℕ) (x : ℝ) (hx : x ≤ 0) :
    0 ≤ (-1:ℝ)^n * (poly n x - exp x) := by
  induction n generalizing x with
  | zero => simpa [poly_zero] using (Real.exp_le_one_iff.mpr hx)
  | succ n ih =>
    let f (y : ℝ) := (-1:ℝ)^n * (poly (n+1) y - exp y)
    have hf (y : ℝ) : HasDerivAt f ((-1:ℝ)^n * (poly n y - exp y)) y :=
      ((poly_deriv n y).sub (Real.hasDerivAt_exp y)).const_mul _
    have mono : MonotoneOn f (Set.Iic 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).hasDerivWithinAt)
        (fun y hy => ih y (interior_subset hy))
    have h := mono (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr le_rfl) hx
    simpa [f, poly_at_zero, pow_succ] using h

lemma scale_den (j : ℕ) :
    (den j : ℝ) = (1568:ℝ)^j * j.factorial * (2*(j:ℝ)+1) * oddProd j := by
  induction j with
  | zero => simp [den, oddProd]
  | succ j ih =>
    rw [den, Nat.cast_mul, ih, oddProd, step, Nat.factorial_succ, pow_succ]
    push_cast
    ring

lemma den_pos (j : ℕ) : 0 < (den j : ℝ) := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    rw [den, Nat.cast_mul, step]
    positivity

lemma real_width (k j : ℕ) :
    (width k j : ℝ) = (2*(k:ℝ)+1)^(2*j+1) - (2*(k:ℝ)-1)^(2*j+1) := by
  unfold width
  split
  next h =>
    subst k
    simp [pow_succ, pow_mul]
    ring
  next h =>
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) _), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    rfl

def prec : ℝ := 25/392

def term (k j : ℕ) : ℝ :=
  (-prec)^j / j.factorial *
    ((((k:ℝ)+1/2)^(2*j+1) - ((k:ℝ)-1/2)^(2*j+1)) / ((2*j+1:ℕ):ℝ))

lemma term_scaled (k j : ℕ) :
    2*(den j : ℝ) * term k j = (-1:ℝ)^j * coeff k j := by
  unfold term prec coeff
  rw [scale_den, Nat.cast_mul, Nat.cast_mul, real_width]
  push_cast
  rw [show (k:ℝ)+1/2 = (2*(k:ℝ)+1)/2 by ring,
      show (k:ℝ)-1/2 = (2*(k:ℝ)-1)/2 by ring, div_pow, div_pow]
  rw [show (2:ℝ)^(2*j+1) = 4^j*2 by rw [pow_succ, pow_mul]; norm_num]
  rw [show (-(25/392):ℝ)^j = (-1)^j*25^j/392^j by rw [← mul_pow, ← div_pow]; ring]
  rw [show (1568:ℝ)^j = 4^j*392^j by rw [← mul_pow]; norm_num]
  field_simp

lemma neg_one_pow (j : ℕ) : (-1:ℝ)^j = if j%2 = 0 then 1 else -1 := by
  split
  next h => rw [show j = 2*(j/2) by omega, pow_mul]; norm_num
  next h => rw [show j = 2*(j/2)+1 by omega, pow_succ, pow_mul]; norm_num

lemma sum_scaled (k n : ℕ) :
    2*(den n : ℝ) * ∑ j ∈ Finset.range (n+1), term k j = (pos k n : ℝ) - neg k n := by
  induction n with
  | zero => simp only [Nat.zero_add, Finset.sum_range_one, term_scaled, pow_zero, one_mul, pos, neg,
      Nat.cast_zero, sub_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, term_scaled, den, Nat.cast_mul,
      show ∀ x : ℝ, 2*((den n:ℝ)*step n)*x = 2*(den n:ℝ)*x*step n by intro; ring, ih,
      neg_one_pow, pos, neg]
    split <;> push_cast <;> ring

lemma integral_poly (k n : ℕ) :
    2*(den n:ℝ) * (∫ x in (k:ℝ)-1/2..(k:ℝ)+1/2, poly n (-prec * x^2)) =
      (pos k n:ℝ) - neg k n := by
  rw [← sum_scaled]
  congr 1
  unfold poly
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_pow, ← pow_mul, mul_div_right_comm]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [term, Nat.cast_add, Nat.cast_one]

end
end Frodo.Security.Gaussian.BinCheck
