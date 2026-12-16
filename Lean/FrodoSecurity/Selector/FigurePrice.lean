import Selector.FigureBuffers
import Selector.ClassicalModel

/-! Arithmetic for the public selector in standard FrodoKEM-640. The
one-column test gap and the frequency certificate are explicit inputs. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open Figure5Profile (Seed)
open Figure5Expansion (table4)
open GHS25.Selector.ClassicalAccess (price correction)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem seed_count (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) : Fintype.card (Seed p) = 2^256 := by
  have len : 8*p.seedSEBytes = 256 := by
    simp [Profile.seedSEBytes, Profile.secBytes, Profile.b, level, variant]
  rw [← len, ← Fintype.card_congr (SeededEncryption.bytesEquiv p.seedSEBytes),
    Fintype.card_fun, Fintype.card_fin]
  simp only [Fintype.card_fin, pow_mul]
  rfl

theorem fit640 (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (u : ℕ) (hu : u = 2^32) :
    Nonempty (Fin u ↪ Seed p) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, seed_count p level variant, hu]
  norm_num

private theorem small_table (p : Profile) (level : p.level = .l640) :
    table4 p ≤ 1 / 2^138 := by
  simp only [table4, SamplerLaw.level, level, FailureBounds.failureTenths]
  rw [one_div, ← Real.rpow_natCast (2:ℝ) 138, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num

/-- Scale by 2^62 and compare fiftieth powers, so the fractional exponent
uses only integer arithmetic. -/
private theorem round_out :
    (9:ℝ)/2^65 + 1/2^72 < 1/(2:ℝ)^(61.82:ℝ) := by
  have h : (1153:ℝ)/1024 < (2:ℝ)^(0.18:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (50:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.18:ℝ) * (50:ℕ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^62)).mp
  rw [← mul_div_assoc, mul_one, ← Real.rpow_natCast (2:ℝ) 62,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    show ((62:ℕ):ℝ) - 61.82 = 0.18 by norm_num]
  exact lt_of_eq_of_lt (by norm_num) h

private theorem numeric {b L : ℕ} {δ e a : ℝ}
    (hb : b ≤ 2^97) (hL : L ≤ 2^98) (nd : 0 ≤ δ) (hd : δ ≤ 1/2^138)
    (he : e ≤ 1/2^33) (ha : a ≤ 1/2^138) (na : 0 ≤ a) :
    9/2^65 + 1/2^126 + ((2^64 : ℕ):ℝ) *
      price (2^32) (2^256) (2^256) b L (((2^32 : ℕ):ℝ)*δ) δ e a < 1/(2:ℝ)^(61.82:ℝ) := by
  apply lt_of_le_of_lt _ round_out
  unfold price correction
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hb' : (b : ℝ) ≤ 2^97 := by exact_mod_cast hb
  have hL' : (L : ℝ) ≤ 2^98 := by exact_mod_cast hL
  have main : (1 + 2 * (2:ℝ)^32 * e) * a ≤ (1 + 2 * 2^32 * (1/2^33)) * (1/2^138) := by
    apply mul_le_mul _ ha na (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
  have pos : (0:ℝ) ≤ 2^32 - 1 := by norm_num
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add main (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity))
      (min_le_right _ _))) (by positivity)))
  calc
    _ ≤ 9/2^65 + 1/2^126 + (2:ℝ)^64 * ((1 + 2*2^32*(1/2^33))*(1/2^138) +
        (2^32*(1/2^138)*(2^32*(2^32-1)/2/2^256 + 2^97*2^32/2^256) +
          2^98*2^32*(1/2^138)/2^256)) := by gcongr
    _ ≤ _ := by norm_num

theorem price640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (hb : b ≤ 2^96 + 3*2^64) (e a : ℝ) (he : e ≤ 1/2^33)
    (ha : a ≤ 1/2^138) (na : 0 ≤ a) :
    let I := Fintype.card (Seed p)
    let L := min I (b+(u*cap+q))
    let D := price u I I b L ((u:ℝ)*table4 p) (table4 p) e a
    9/2^65 + 1/2^126 + (q:ℝ)*D < 1/(2:ℝ)^(61.82:ℝ) := by
  rw [seed_count p level variant, hu, hc, hq]
  apply numeric _ _ _ (small_table p level) he ha na
  · omega
  · apply le_trans (min_le_right _ _)
    norm_num at *
    omega
  · unfold table4
    positivity

end
end Frodo.Security.Figure5Matching
