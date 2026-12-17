import Selector.CertMoment
import Selector.GaussianMoments

/-! # Exact pushforwards from the two integer tapes

The ordinary and smoothed integer laws in the Gaussian comparison reduce
modulo 32768 to the public-key law and convolution of the frequency certificate.
The calculation keeps negative values on the integer tape until this last map.
-/
namespace Frodo.Security.Gaussian

open Finset GHS25.Selector.Shift Frodo.Security.Figure5Matching.Cert640
open scoped GHS25.Selector.Shift.Frodo

noncomputable section
set_option maxHeartbeats 800000

theorem frodoMass_push (y : X) :
    χ.mass y = ∑ i ∈ Icc (-12:ℤ) 12, if (i : X) = y then frodoMass i else 0 := by
  have h : χ.mass y = ∑ x : X, if x = y then χ.mass x else 0 := by simp
  rw [h, sum_support _ (by intro x hx; simp [hx])]
  apply sum_bij' (fun (i : ℕ) _ => ix i) (fun k _ => (k+12).toNat)
  · intro i hi; rw [mem_Icc]; rw [mem_range] at hi; unfold ix; omega
  · intro k hk; rw [mem_range]; rw [mem_Icc] at hk; omega
  · intro i _; unfold ix; omega
  · intro k hk; rw [mem_Icc] at hk; unfold ix; omega
  · intro i hi
    rw [mass_ix _ (mem_range.mp hi)]
    rfl

private theorem pushed_translate (y : X) (b : ℤ) (hb : b.natAbs ≤ 2) :
    χ.mass (y - (b:X)) = ∑ k ∈ Icc (-14:ℤ) 14,
       if (k:X) = y then frodoMass (k-b) else 0 := by
  rw [frodoMass_push]
  have hs : Icc (-12+b) (12+b) ⊆ Icc (-14:ℤ) 14 := by
    intro i hi; rw [mem_Icc] at *; omega
  refine Eq.trans ?_ (sum_subset hs ?_)
  · apply sum_bij' (fun (i : ℤ) _ => i+b) (fun k _ => k-b)
    · intro i hi; rw [mem_Icc] at *; omega
    · intro k hk; rw [mem_Icc] at *; omega
    · intro i _; omega
    · intro k _; omega
    · intro i _
      simp only [Int.cast_add, eq_sub_iff_add_eq, add_sub_cancel_right]
  · intro i _ ho
    rw [mem_Icc] at ho
    simp [frodoMass_zero (i-b) (by omega)]

open private conv_eq from Selector.CertMoment
open private middle first second from Selector.CertMomentData

theorem shifted_push (j : ℕ) (y : X) :
    conv χ.mass (smooth j).mass y = ∑ i ∈ Icc (-14:ℤ) 14,
      if (i:X) = y then shifted frodoMass j false i else 0 := by
  have h0 := pushed_translate y 0 (by decide)
  have h1 := pushed_translate y 1 (by decide)
  have h2 := pushed_translate y 2 (by decide)
  have hn := pushed_translate y (-1) (by decide)
  have hm := pushed_translate y (-2) (by decide)
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, sub_neg_eq_add,
    sub_zero] at h0 h1 h2 hn hm
  have hmid : middle j = middleCount j false := by rfl
  have hf : first j = leftCount j false := by rfl
  have hs : second j = rightCount j false := by rfl
  have hd : (shiftDen:ℝ) = 2^24 := by norm_num [shiftDen]
  rw [conv_eq, hmid, hf, hs, hd, h0, h1, h2, hn, hm]
  simp only [← sum_add_distrib, sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases h : (k:X) = y <;> simp [h, shifted]

end
end Frodo.Security.Gaussian
