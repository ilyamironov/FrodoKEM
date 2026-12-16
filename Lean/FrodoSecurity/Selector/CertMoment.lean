import Selector.CertMomentData
import Selector.CertSupport

/-! The integer moment test implies the Hölder hypothesis for the
actual Frodo coefficient law. Only the 25 signed outcomes with positive
mass matter, even though smoothing can enlarge the support. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector.Shift
open scoped GHS25.Selector.Shift.Frodo
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open private first second middle neighbors point smoothMass ratio term term_sum round_ratio
  from Selector.CertMomentData

noncomputable section

private theorem conv_eq (j : ℕ) (a : X) :
    conv χ.mass (smooth j).mass a =
      χ.mass a * (middle j / (shiftDen:ℝ)) +
      (χ.mass (a - 1) + χ.mass (a + 1)) * (first j / (shiftDen:ℝ)) +
      (χ.mass (a - 2) + χ.mass (a + 2)) * (second j / (shiftDen:ℝ)) := by
  have hp (b : X) (k : ℕ) :
      (∑ x : X, χ.mass x * point b (a - x) k) =
        χ.mass (a - b) * ((k:ℝ)/shiftDen) := by
    have h (x : X) : a - x = b ↔ x = a - b := by
      constructor <;> intro eq
      · rw [← eq]; abel
      · rw [eq]; abel
    simp [point, h]
  simp only [conv, smooth, smoothMass, mul_add, sum_add_distrib, hp, sub_zero, sub_neg_eq_add,
    add_mul]

private theorem pair_le (z : ℤ) (k : ℕ) :
    (neighbors z.natAbs k : ℝ) / 65536 ≤
      χ.mass ((z:X) - k) + χ.mass ((z:X) + k) := by
  have eq : neighbors z.natAbs k = cnt (z - k).natAbs + cnt (z + k).natAbs := by
    unfold neighbors
    by_cases h : 0 ≤ z
    · rw [Nat.add_comm (cnt _)]
      congr 2 <;> omega
    · congr 2 <;> omega
  rw [eq, Nat.cast_add, add_div]
  simpa only [Int.cast_add,Int.cast_sub, Int.cast_natCast] using
    add_le_add (cnt_le_mass (z-k)) (cnt_le_mass (z+k))

private theorem rho_lower (j : ℕ) (z : ℤ) :
    (rho j z.natAbs:ℝ) / (65536 * shiftDen) ≤
      conv χ.mass (smooth j).mass (z : X) := by
  rw [conv_eq]
  have h1 := pair_le z 1
  have h2 := pair_le z 2
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat] at h2
  refine le_trans ?_ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (cnt_le_mass z) (by positivity))
    (mul_le_mul_of_nonneg_right h1 (by positivity)))
    (mul_le_mul_of_nonneg_right h2 (by positivity)))
  unfold rho
  push_cast
  rw [div_mul_eq_div_div, add_div, add_div, add_div, add_div]
  apply le_of_eq
  ring

private theorem moment_mono {p q b r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hq' : q ≤ p) (hbr : b ≤ q * r) :
    p * (b / p)^433 ≤ q * r^433 := by
  rcases hp.eq_or_lt with h|h
  · rw [← h, zero_mul]
    positivity
  have hratio : b / p ≤ r := by
    apply (div_le_iff₀ h).mpr
    rw [mul_comm]
    exact hbr.trans (mul_le_mul_of_nonneg_right hq' hr)
  rw [show 433 = 432 + 1 by rfl, pow_succ' _ 432, pow_succ' r 432,
    ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h.ne']
  exact mul_le_mul hbr (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
    (by positivity)

private theorem term_upper (j i m : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hm : a ≤ (m:ℝ) / scale) (hi : i < 25) :
    let x := (ix i : X)
    let p := conv χ.mass (smooth j).mass x
    p * (χ.mass x * a / p)^433 ≤
      (term j (ix i).natAbs m:ℝ) / ((65536 * shiftDen) * (scale:ℝ)^433) := by
  let k := (ix i).natAbs
  have sd : 0 < (shiftDen:ℝ) := by norm_num [shiftDen]
  have sc : 0 < (scale:ℝ) := by norm_num [scale]
  have low := rho_lower j (ix i)
  have pos := χ.nonneg (ix i : X)
  have hp := le_trans (by positivity) low
  change _ ≤ (term j k m:ℝ) / _
  unfold term
  rw [Nat.cast_mul,Nat.cast_pow, ← div_mul_div_comm, ← div_pow]
  apply moment_mono hp (by positivity) (by positivity) (by positivity) low
  refine le_trans (mul_le_mul_of_nonneg_left hm pos) ?_
  rw [mass_ix i hi, div_mul_div_comm, div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (cnt k : ℝ) * shiftDen * m ≤ (rho j k : ℝ) * ratio j k m := by
    exact_mod_cast round_ratio j k m
  convert mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 65536 * scale) using 1
  ring

/-- A rounded integer witness for the 25 nonzero masses discharges
the full moment condition on the 32768-element residue ring. -/
theorem moment_bound (j : ℕ) (f : X → ℝ) (hf : ∀ a, 0 ≤ f a) (M : ℕ → ℕ)
    (hfM : ∀ i, i < 25 → f (ix i : X) ≤ (M (ix i).natAbs : ℝ)/scale)
    (n : ℕ) (h : momentOK j M n = true) :
    let ρ := conv χ.mass (smooth j).mass
    (∑ a, ρ a * (χ.mass a * f a / ρ a)^433) ≤ ((n : ℝ)/scale)^433 := by
  let ρ := conv χ.mass (smooth j).mass
  let g (a : X) := ρ a * (χ.mass a * f a / ρ a)^433
  let w (i : ℕ) := term j (ix i).natAbs (M (ix i).natAbs)
  have sd : 0 < (shiftDen:ℝ) := by norm_num [shiftDen]
  have sc : 0 < (scale:ℝ) := by norm_num [scale]
  change (∑ a, g a) ≤ _
  rw [sum_support g (by intro a ha; simp [g, ha])]
  calc
    _ ≤ ∑ i ∈ range 25, (w i:ℝ) / ((65536 * shiftDen) * (scale:ℝ)^433) := by
      apply sum_le_sum
      intro i hi
      have lt := mem_range.mp hi
      exact term_upper j i _ _ (hf _) (hfM i lt) lt
    _ ≤ (65536 * shiftDen * (n:ℝ)^433) / ((65536 * shiftDen) * (scale:ℝ)^433) := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast term_sum j M n h
    _ = _ := by rw [mul_div_mul_left _ _ (by positivity), div_pow]

end

end Frodo.Security.Figure5Matching.Cert640
