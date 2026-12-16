import Selector.CertLagTable
import Selector.CertMagnitude
import Selector.CertRows
import Selector.CertAggregate

/-! Connect the integer magnitude checks to the exact Fourier transform.
Pair j and 2048−j. For high frequencies, keep the x = 1 term and use the
triangle inequality (equivalently cos ≤ 1) for the other multipliers. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector GHS25.Selector.Shift
open scoped GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open Finset

private theorem one_lag {p c a b s : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (h₀ : a / s ≤ p) (h₁ : p ≤ (a+1) / s) (hc : c ≤ 1) (hb : c ≤ b/s) :
    p*c ≤ (a*b+s)/s^2 := by
  calc
    _ = (a/s)*c + (p-a/s)*c := by ring
    _ ≤ (a/s)*(b/s) + (p-a/s)*1 := add_le_add
      (mul_le_mul_of_nonneg_left hb (div_nonneg ha hs.le))
      (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h₀))
    _ ≤ (a/s)*(b/s) + ((a+1)/s-a/s)*1 := by
      simp only [mul_one]
      exact add_le_add le_rfl (sub_le_sub h₁ le_rfl)
    _ = _ := by field_simp; ring

private theorem sum_cast (f : ℕ → ℤ) (n : ℕ) :
    (sumZ f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumZ]
  | succ k ih => rw [sumZ, Int.cast_add, ih, sum_range_succ]

private theorem bound_by_square (j : Fin grid) (x t : ℕ) (hx : x < 13)
    (hc : ∀ k : ℕ, Real.cos (2*Real.pi*((k*j.val:ℕ):ℝ)/grid) ≤
      (cosHi (k*t) : ℝ)/scale) (ok : squareOK t x = true) :
    Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j x ≤ (row t x : ℝ)/scale := by
  have scalePos : (0 : ℝ) < scale := by unfold scale; norm_num
  have check : squareHi t x ≤ (row t x : ℤ)^2 := of_decide_eq_true ok
  have val : (squareHi t x : ℝ) ≤ (row t x : ℝ)^2 := by exact_mod_cast check
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mag_sq, lag_group x (fun k => Real.cos (2*Real.pi*((k*j.val:ℕ):ℝ)/grid)), div_pow]
  apply le_trans _ (div_le_div_of_nonneg_right val (by positivity))
  rw [squareHi, sum_cast, sum_div]
  refine sum_le_sum fun l hl => ?_
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  apply one_lag scalePos (Nat.cast_nonneg _) (lag_lower x l hx (mem_range.mp hl))
    (lag_upper x l hx (mem_range.mp hl)) (Real.cos_le_one _) (hc _)

private theorem fold_cos (j : Fin grid) (k : ℕ) :
    Real.cos (2*Real.pi*((k*j.val:ℕ):ℝ)/grid) ≤ (cosHi (k*distFreq j) : ℝ)/scale := by
  refine le_trans (le_of_eq ?_) (cos_bound (k*distFreq j))
  unfold distFreq grid
  rcases le_total j.val (2048-j.val) with h | h
  · rw [min_eq_left h]
  · have b : j.val ≤ 2048 := j.isLt.le
    rw [min_eq_right h, ← Real.cos_nat_mul_two_pi_sub _ k]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub b]
    push_cast
    ring

theorem at_mag (j : Fin grid) (x : ℕ) (hx : x < 13) :
    Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j x ≤
      (row (distFreq j) x : ℝ)/scale := by
  by_cases h : distFreq j < 64
  · exact bound_by_square j x _ hx (fold_cos j) (near_squares ⟨_,h⟩ ⟨x,hx⟩)
  by_cases hx1 : x = 1
  · subst x
    have hd : distFreq j ≤ 1024 := by unfold distFreq; omega
    let i : Fin 961 := ⟨distFreq j - 64, by omega⟩
    have eq : i.val + 64 = distFreq j := Nat.sub_add_cancel (by omega)
    have ok := far_squares i
    rw [eq] at ok
    exact bound_by_square j 1 _ hx (fold_cos j) ok
  · have eq : row (distFreq j) x = row 0 x := by simp [row, h, hx1]
    rw [eq]
    refine bound_by_square j x 0 hx ?_ (near_squares ⟨0, by decide⟩ ⟨x,hx⟩)
    intro k
    apply (Real.cos_le_one _).trans
    have z := cos_bound 0
    simpa using z

theorem mark_at (j : Fin grid) (i : ℕ) (hi : i < 25) :
    Envelope.mark χ.mass lift tilt (Envelope.root grid) j (ix i : X) ≤
      (row (distFreq j) (ix i).natAbs : ℝ)/scale := by
  rw [Envelope.mark, lift_ix i hi]
  have hx : (ix i).natAbs < 13 := by unfold ix; omega
  have b := at_mag j _ hx
  rw [Int.natCast_natAbs] at b
  rcases le_total 0 (ix i) with h | h
  · rwa [abs_of_nonneg h] at b
  · rwa [abs_of_nonpos h, mag_neg] at b

end
end Frodo.Security.Figure5Matching.Cert640
