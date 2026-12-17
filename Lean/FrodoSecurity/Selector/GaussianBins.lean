import Selector.GaussianBinsMass

/-! # Tail domination for the rounded normal law

At absolute value 13 use the finite enclosures directly. For every larger
absolute value, translate the unit interval toward zero. Already at the near
endpoint 13.5, the ratio of densities is bounded by exp(-11) for either
translation, which suffices for both constants.
-/

namespace Frodo.Security.Gaussian
open MeasureTheory Real BinCheck
noncomputable section
set_option maxHeartbeats 800000

private lemma expEleven : exp (-11) ≤ 49/2^21 := by
  have e : (27:ℝ) / 10 ≤ exp 1 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) e 11
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
  apply le_trans _ h
  norm_num

private lemma translated (x : ℝ) (hx : 27/2 ≤ x) (d c : ℕ)
    (hd : (d = 11 ∧ c = 110) ∨ (d = 13 ∧ c = 49)) :
    exp (-prec * x^2) ≤ (c:ℝ)/2^21 * exp (-prec * (x-d)^2) := by
  have hp : -prec*x^2 ≤ -11 + -prec*(x-d)^2 := by
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold prec <;> push_cast <;> linarith
  refine le_trans (Real.exp_le_exp.mpr hp) ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply le_trans expEleven
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

private lemma tail_pos (k : ℤ) (hk : 13 ≤ k) (d c : ℕ)
    (hd : (d = 11 ∧ c = 110) ∨ (d = 13 ∧ c = 49)) :
    bin k ≤ (c:ℝ) / 2^21 * bin (k-d) := by
  by_cases h : k = 13
  · subst k
    refine (binHi 13 (by decide)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (binLo (13-d) (by omega)) (by positivity)))
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [lo, hi]
  have hk' : (14:ℝ) ≤ k := by exact_mod_cast (show 14 ≤ k by omega)
  unfold bin
  rw [Int.cast_sub, Int.cast_natCast, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [show (k:ℝ)-d-1/2 = (k:ℝ)-1/2-d by ring,
      show (k:ℝ)-d+1/2 = (k:ℝ)+1/2-d by ring, ← intervalIntegral.integral_comp_sub_right,
      ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  exact translated x (by linarith [hx.1]) d c hd

theorem binTail (k : ℤ) (hk : 13 ≤ k.natAbs) (d c : ℕ)
    (hd : (d = 11 ∧ c = 110) ∨ (d = 13 ∧ c = 49)) :
    bin k ≤ (c:ℝ) / 2^21 * (bin (k-d) + bin (k+d)) := by
  rcases le_total 0 k with hk' | hk'
  · exact (tail_pos k (by omega) d c hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (bin_nonneg _)) (by positivity))
  · have h := tail_pos (-k) (by omega) d c hd
    rw [bin_neg, show -k - d = -(k+d) by omega, bin_neg] at h
    exact h.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (bin_nonneg _)) (by positivity))

end
end Frodo.Security.Gaussian
