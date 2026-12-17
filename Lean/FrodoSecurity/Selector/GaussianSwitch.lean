import Selector.GaussianBins
import Selector.GaussianMoments
import Selector.GaussianProduct

/-! # The one-column Gaussian switch

A selector is a bounded, nonnegative kernel on a column of 1280 integer inputs.
Its chance of identifying the planted user in the all-Frodo distribution is
at most 1 / 2^32. The comparison uses the acceptance gap of the balanced
translated-column test. Its signed displacement cancels the Gaussian tails
before the order-2048 comparison is applied to a rare selection event.
-/

namespace Frodo.Security.Gaussian
open Finset
noncomputable section
set_option maxHeartbeats 800000

/-- Selection multiplier for a reverse bound B, upper bound l on total
single-coordinate shift probability, and Gaussian distinguishing gap e. -/
def factor (B l e : ℝ) : ℝ :=
  (2^32 * (1.06:ℝ)^1280 * ((B + 2*2^32*e)/(1-l))^2047) ^ (1/(2048:ℝ))

private lemma gain_ge_one (B l e : ℝ) (hB : 1 ≤ B) (hl : 0 ≤ l) (hl1 : l < 1) (he : 0 ≤ e) :
    1 ≤ 2^32 * (1.06:ℝ)^1280 * ((B + 2*2^32*e)/(1-l))^2047 := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num))
  · apply one_le_pow₀
    rw [le_div_iff₀ (sub_pos.mpr hl1)]
    linarith

theorem factor_ge_one (B l e : ℝ) (hB : 1 ≤ B) (hl : 0 ≤ l) (hl1 : l < 1) (he : 0 ≤ e) :
    1 ≤ factor B l e :=
  Real.one_le_rpow (gain_ge_one B l e hB hl hl1 he) (by norm_num)

theorem factor_pow (B l e : ℝ) (hB : 1 ≤ B) (hl : 0 ≤ l) (hl1 : l < 1) (he : 0 ≤ e) :
    factor B l e ^ 2048 = 2^32 * (1.06:ℝ)^1280 * ((B + 2*2^32*e)/(1-l))^2047 := by
  unfold factor
  rw [show (1/(2048:ℝ)) = ((2048:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow
    (zero_le_one.trans (gain_ge_one B l e hB hl hl1 he)) (by decide)

private lemma rescale {n : ℕ} {p v u a V : ℝ} (hv : 0 ≤ v)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (h : p ^ (n+1) ≤ a * v ^ n) (hv' : v*u ≤ V) :
    (p*u)^(n+1) ≤ u * a * V^n := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hu _)).trans
  calc
    _ = u * a * (v*u)^n := by rw [pow_succ u, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hv hu) hv' _)
      (mul_nonneg hu ha)

private lemma cancel {v p t u B l h e : ℝ} (hv : 0 ≤ v)
    (hu : 0 < u) (hl : 2*1280*h ≤ l) (hl1 : l < 1)
    (hrev : p ≤ B/u + h*t)
    (hgap : |(1 - 2*1280*h)*v + h*t - p| ≤ 2*e) :
    v*u ≤ (B + 2*u*e)/(1-l) := by
  have h1 : (1-l)*v ≤ B/u + 2*e := by
    linarith only [(abs_le.mp hgap).2, hrev, mul_le_mul_of_nonneg_right hl hv]
  rw [le_div_iff₀ (sub_pos.mpr hl1)]
  have h2 := mul_le_mul_of_nonneg_right h1 hu.le
  rw [add_mul, div_mul_cancel₀ _ hu.ne'] at h2
  linarith only [h2]

theorem bin_bounds_certified : BinBounds bin := ⟨bin_nonneg, binLo, binHi, binTail⟩

variable {K : (Fin 1280 → ℤ) → ℝ} {j d c : ℕ} {B l e : ℝ}

private theorem reverse_bound
    (hp : (d = 11 ∧ c = 110 ∧ B = 1 ∧ l = 0.135) ∨
      (d = 13 ∧ c = 49 ∧ B = 1.72 ∧ l = 0.06))
    (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hord : prob 1280 K frodoMass ≤ 1/2^32) :
    prob 1280 K bin ≤ B / 2^32 + (c:ℝ)/2^21 * shiftSum 1280 K bin d := by
  have hd : (d = 11 ∧ c = 110) ∨ (d = 13 ∧ c = 49) := by tauto
  have hb := bin_bounds_certified
  have hpos (k : ℤ) (h : k ∈ Icc (-12:ℤ) 12) : 0 < frodoMass k := by
    rw [mem_Icc] at h
    exact frodoMass_pos k (by omega)
  have hzero (k : ℤ) (h : k ∉ Icc (-12:ℤ) 12) :
      residual bin d ((c:ℝ)/2^21) k = 0 := by
    rw [mem_Icc] at h
    exact residual_zero hb d c hd k (by omega)
  have use (i : ℕ) (hB : 0 ≤ B)
      (h : (2:ℝ)^32 * revMoment d c (i+1)^1280 ≤ B^(i+1)) :=
    prob_reverse (a := i+1) (by omega) hk hk1 bin_nonneg bin_hasSum.summable
      (h := (c:ℝ)/2^21) (by positivity) frodoMass_nonneg hpos frodoMass_hasSum.summable
      hzero (reverse_moment hb d c i) (by positivity) hB h hord
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact use 1023 (by norm_num) reverse_power_11
  · rw [show (1.72:ℝ) = 43/25 by norm_num] at use ⊢
    exact use 49 (by norm_num) reverse_power_13

/-- Transfer the balanced test's absolute gap to a probability bound under
the original Frodo coefficient law. Both parameter choices are proved. -/
theorem switch_bound
    (hp : (d = 11 ∧ c = 110 ∧ B = 1 ∧ l = 0.135) ∨
      (d = 13 ∧ c = 49 ∧ B = 1.72 ∧ l = 0.06))
    (hj : j < 10) (he : 0 ≤ e) (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hord : prob 1280 K frodoMass ≤ 1/2^32)
    (hgap : |(1 - 2*1280*((c:ℝ)/2^21)) * prob 1280 K (shifted bin j true) +
      ((c:ℝ)/2^21) * shiftSum 1280 K bin d - prob 1280 K bin| ≤ 2 * e) :
    prob 1280 K (shifted frodoMass j false) * 2^32 ≤ factor B l e := by
  obtain ⟨hB,hl,hl1,hmass⟩ : 1 ≤ B ∧ 0 ≤ l ∧ l < 1 ∧ 2*1280*((c:ℝ)/2^21) ≤ l := by
    rcases hp with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num
  have hv := prob_nonneg hk (shifted_nonneg bin_nonneg j true)
  have hv' := cancel hv (by positivity) hmass hl1 (reverse_bound hp hk hk1 hord) hgap
  have hm := forward_moment bin_bounds_certified ⟨j,hj⟩
  rw [show (53:ℝ)/50 = 1.06 by norm_num] at hm
  have hp' := prob_pow_le (a:=2048) (by decide) hk hk1
    (shifted_nonneg frodoMass_nonneg j false) (shifted_nonneg bin_nonneg j true)
    (s:=Icc (-14:ℤ) 14)
    (fun k h => shifted_pos bin_bounds_certified ⟨j,hj⟩ k (by rw [mem_Icc] at h; omega))
    (shifted_hasSum bin_hasSum ⟨j,hj⟩ true).summable
    (fun k h => shifted_zero j k (by rw [mem_Icc] at h; omega)) hm
  apply le_of_pow_le_pow_left₀ (show 2048 ≠ (0:ℕ) by decide)
    (zero_le_one.trans (factor_ge_one B l e hB hl hl1 he))
  rw [factor_pow B l e hB hl hl1 he]
  exact rescale (n := 2047) hv (by positivity) (by positivity) hp' hv'

end
end Frodo.Security.Gaussian
