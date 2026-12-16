import Selector.FigurePrice
import Selector.FigureSelection

/-! The frequency certificate leaves enough margin for the two shared
expansion corrections at the standard FrodoKEM-640 query caps. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open Figure5Expansion (table4)
open GHS25.Selector.ClassicalAccess (correction)
open private seed_count small_table from Selector.FigurePrice
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem transfer640_le (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (hb : b ≤ 2^96 + 3*2^64) :
    transferCost p u cap q b ≤ 1/(2:ℝ)^162 := by
  unfold transferCost
  rw [seed_count p level variant, hu, hc, hq]
  have hL : min (2^256) (b + (2^32 * 2^64 + 2^64)) ≤ 2^98 := by
    apply le_trans (min_le_right _ _)
    norm_num at *
    omega
  have hb' : (b:ℝ) ≤ 2^97 := by exact_mod_cast (show b ≤ 2^97 by omega)
  have hL' : ((min (2^256) (b + (2^32 * 2^64 + 2^64)):ℕ):ℝ) ≤ 2^98 := by
    exact_mod_cast hL
  have hs := small_table p level
  have hn : 0 ≤ table4 p := by unfold table4; positivity
  have pos : (0:ℝ) ≤ 2^32 - 1 := by norm_num
  unfold correction
  refine le_trans (add_le_add le_rfl (min_le_right _ _)) ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2:ℝ)^32 * (1/2^138) * (2^32*(2^32-1)/2/2^256 + 2^97*2^32/2^256) +
        2^98*2^32*(1/2^138)/2^256 := by gcongr
    _ ≤ _ := by norm_num

/-- The complete selected failure charge, including both expansion costs. -/
theorem selected_price640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (hb : b ≤ 2^96 + 3*2^64) (e a : ℝ) (he : e ≤ 1/2^33)
    (ha : a + 1/(2:ℝ)^162 ≤ 1/(2:ℝ)^(138.352:ℝ)) (na : 0 ≤ a) :
    (q:ℝ)*selectionBound p u cap q b e a ≤ 1/(2:ℝ)^(73.352:ℝ) := by
  have hgap : 1 + 2*(u:ℝ)*e ≤ 2 := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))) ?_
    rw [hu]
    norm_num
  have bound : selectionBound p u cap q b e a ≤ 2 * (1/(2:ℝ)^(138.352:ℝ)) := by
    unfold selectionBound
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hgap na)
      (transfer640_le p level variant u cap q b hu hc hq hb)) ?_
    linarith only [ha, show (0:ℝ) < 1/2^162 by positivity]
  refine le_trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg q)) ?_
  rw [hq, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_succ,
    ← mul_div_assoc, mul_one, ← Real.rpow_natCast (2:ℝ) (64+1),
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), one_div,
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end
end Frodo.Security.Figure5Matching
