import CoherentTransfer
import Selector.CertSampler

/-! The FrodoKEM-640 row for the public selection bound with direct
coherent expansion queries. Keep the one-column gap separate from the
shared-table correction. A second bound uses only the union estimate
for the worst user. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5Expansion Figure5Matching
open Frodo.KEM (Profile)
open private Figure5Matching.seed_count Figure5Matching.small_table from Selector.FigurePrice
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 10000

namespace Coherent

/-- The coefficient on the fresh worst user for the largest query budget. -/
def hidden640 : ℝ :=
  2^32 * (2^32 - 1) / 2 / 2^256 + 4 * (2^96 + 3 * 2^64)^2 * 2^32 / 2^256

private theorem correction640 {b : ℕ} {B δ : ℝ}
    (hb : b ≤ 2^96 + 3*2^64) (nn : 0 ≤ B) (hs : δ ≤ 1/2^138) :
    B * ((2:ℝ)^32 * (2^32 - 1) / 2 / 2^256 + 4 * (b:ℝ)^2 * 2^32 / 2^256) +
      Real.sqrt ((2:ℝ)^32 * δ / 2^256) ≤
    B * hidden640 + 1/2^181 := by
  have hb' : (b : ℝ) ≤ 2^96 + 3*2^64 := by exact_mod_cast hb
  have sq : Real.sqrt ((2:ℝ)^32 * δ / 2^256) ≤ 1/2^181 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) (by norm_num)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ nn) sq
  unfold hidden640
  gcongr

private theorem round_selected :
    2 * (1/(2:ℝ)^(138.352:ℝ)) + (1/2^118 * hidden640 + 1/2^181) ≤
      1/(2:ℝ)^(137.35:ℝ) := by
  have step : (801:ℝ)/800 ≤ (2:ℝ)^(0.002:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (500:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.002:ℝ) * (500:ℕ) = ((1:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, div_le_iff₀ (by positivity), pow_one]
    have h : (801:ℕ)^500 ≤ 2*800^500 := by decide +kernel
    exact_mod_cast h
  have small : (2:ℝ)^(138.352:ℝ) ≤ (2:ℝ)^139 := by
    rw [← Real.rpow_natCast (2:ℝ) 139]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < (2:ℝ)^(138.352:ℝ))).mp
  rw [add_mul, mul_assoc (2:ℝ), one_div, inv_mul_cancel₀ (by positivity), mul_one,
    one_div (2 ^ (137.35 : ℝ) : ℝ), inv_mul_eq_div, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    show (138.352:ℝ) - 137.35 = 1 + 0.002 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left step (by positivity))
  have hp : (0:ℝ) ≤ 1/2^118 * hidden640 + 1/2^181 := by unfold hidden640; norm_num
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left small hp)) ?_
  unfold hidden640
  norm_num

private theorem round_union :
    2 * (1/(2:ℝ)^(138.352:ℝ)) + (2^32 * (1/(2:ℝ)^(138.7:ℝ)) * hidden640 + 1/2^181) ≤
      1/(2:ℝ)^(135.9:ℝ) := by
  have h1 : (5:ℝ)/4 ≤ (2:ℝ)^(0.352:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (125:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.352:ℝ) * (125:ℕ) = ((44:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2 : (8:ℝ)/5 ≤ (2:ℝ)^(0.7:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (10:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.7:ℝ) * (10:ℕ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h3 : (2:ℝ)^(0.9:ℝ) ≤ 19/10 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (10:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.9:ℝ) * (10:ℕ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [show (138.352:ℝ) = (138:ℕ) + (0.352:ℝ) by norm_num,
    show (138.7:ℝ) = (138:ℕ) + (0.7:ℝ) by norm_num,
    show (135.9:ℝ) = (135:ℕ) + (0.9:ℝ) by norm_num]
  simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  have hh : 0 ≤ hidden640 := by unfold hidden640; norm_num
  calc
    _ ≤ 2 * (1/((2:ℝ)^138 * (5/4))) +
        (2^32 * (1/((2:ℝ)^138 * (8/5))) * hidden640 + 1/2^181) := by gcongr
    _ ≤ 1/((2:ℝ)^135 * (19/10)) := by unfold hidden640; norm_num
    _ ≤ _ := by gcongr

end Coherent

open Coherent (hidden640)
variable (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u b : ℕ) (hu : u = 2^32) (hb : b ≤ 2^96 + 3*2^64)

include hb in
/-- The exact regular-profile bound, leaving both the normal-form gap
and any verified upper bound on the expected maximum explicit. -/
theorem coherent_price640 (B e : ℝ) (nB : 0 ≤ B) (ne : 0 ≤ e) :
    (1 + 2 * (u:ℝ) * e) * ((frequency640 p level variant u hu).estimate p.n).delta +
        coherentCorrection p u b B ≤
    (1 + 2 * 2^32 * e) * (1/(2:ℝ)^(138.352:ℝ)) + (B * hidden640 + 1/2^181) := by
  have corr : coherentCorrection p u b B ≤ B * hidden640 + 1/2^181 := by
    unfold coherentCorrection
    rw [Figure5Matching.seed_count p level variant, hu]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact Coherent.correction640 hb nB (Figure5Matching.small_table p level)
  have step := mul_le_mul_of_nonneg_left (frequency640_le p level variant u hu)
    (show 0 ≤ 1 + 2 * (u:ℝ) * e by positivity)
  refine add_le_add (step.trans_eq ?_) corr
  rw [show (u:ℝ) = 2^32 by rw [hu]; norm_num]

include hb in
/-- The normal-form advantage threshold doubles only the fresh term. -/
theorem coherent_threshold640 (B e : ℝ) (nB : 0 ≤ B) (ne : 0 ≤ e) (he : e ≤ 1/2^33) :
    (1 + 2 * (u:ℝ) * e) * ((frequency640 p level variant u hu).estimate p.n).delta +
        coherentCorrection p u b B ≤
    2 * (1/(2:ℝ)^(138.352:ℝ)) + (B * hidden640 + 1/2^181) := by
  apply (coherent_price640 p level variant u b hu hb B e nB ne).trans
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))) (by norm_num)

include hb in
/-- The public-choice entry on page 7, using the external statistical
estimate only at the weaker precision B ≤ 2^(-118). -/
theorem coherent_selected640 (e : ℝ) (ne : 0 ≤ e) (he : e ≤ 1/2^33) :
    (1 + 2 * (u:ℝ) * e) * ((frequency640 p level variant u hu).estimate p.n).delta +
        coherentCorrection p u b (1/2^118) ≤
      1/(2:ℝ)^(137.35:ℝ) :=
  (coherent_threshold640 p level variant u b hu hb _ e (by positivity) ne he).trans
    Coherent.round_selected

include hb in
/-- Using the Lean-only union bound for the small key-table terms. -/
theorem coherent_union640 (e : ℝ) (ne : 0 ≤ e) (he : e ≤ 1/2^33) :
    (1 + 2 * (u:ℝ) * e) * ((frequency640 p level variant u hu).estimate p.n).delta +
        coherentCorrection p u b ((u:ℝ) * table4 p) ≤
      1/(2:ℝ)^(135.9:ℝ) := by
  have nt : 0 ≤ table4 p := by unfold table4; positivity
  apply (coherent_threshold640 p level variant u b hu hb _ e (by positivity) ne he).trans
  have hδ : table4 p = 1/(2:ℝ)^(138.7:ℝ) := by
    simp only [table4, SamplerLaw.level, level, FailureBounds.failureTenths]
    rw [one_div, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    norm_num
  rw [hδ, show (u:ℝ) = 2^32 by rw [hu]; norm_num]
  exact Coherent.round_union

/-- When the prefix uses at most 2^90 key-domain queries the union
estimate by itself suffices for the displayed 137.35-bit result.
No restriction is placed on calls confined to the encryption domain. -/
theorem coherent_union_small640 (hb : b ≤ 2^90) (e : ℝ) (ne : 0 ≤ e) (he : e ≤ 1/2^33) :
    (1 + 2 * (u:ℝ) * e) * ((frequency640 p level variant u hu).estimate p.n).delta +
        coherentCorrection p u b ((u:ℝ) * table4 p) ≤
      1/(2:ℝ)^(137.35:ℝ) := by
  refine le_trans (add_le_add le_rfl ?_)
    (coherent_selected640 p level variant u (2^96 + 3*2^64) hu le_rfl e ne he)
  unfold coherentCorrection
  rw [Figure5Matching.seed_count p level variant, hu]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
  refine add_le_add ?_ le_rfl
  have hb' : (b:ℝ) ≤ 2^90 := by exact_mod_cast hb
  have hh := Figure5Matching.small_table p level
  have positive : (0:ℝ) ≤ 2^32 - 1 := by norm_num
  calc
    _ ≤ 2^32 * (1/(2:ℝ)^138) *
        (2^32 * (2^32 - 1) / 2 / 2^256 + 4 * (2^90)^2 * 2^32 / 2^256) := by gcongr
    _ ≤ _ := by norm_num

end
end Frodo.Security.SeedOnly.Wire
