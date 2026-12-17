import SelTransfer640Column
import Selector.CertSampler
import Selector.FigurePrice

/-! Shared expansion and exact FrodoKEM-640 coefficient law. The only
quantitative input in each corollary is the gap of the single public-seed
column test defined by the selector. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5Expansion Figure5Matching
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open GHS25.Selector.ClassicalAccess (correction)
open private Figure5Matching.seed_count Figure5Matching.small_table from Selector.FigurePrice
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
  (base : Primitives) (u : ℕ) [NeZero u] (hu : u = 2^32)
  (f : RawTable p → (Fin u → Pub p) → Fin u → ℝ)
  (valid : ∀ pk, GHS25.Selector.Seed.IsSelection (averagedVisits f pk))

include level variant hu in
omit [NeZero u] in
/-- Even allowing the entire encryption tag in the public procedure,
the empirical term is at most 2^(-181). Key-label coincidences cost
less than the remaining slack in the certificate. -/
theorem selCorrection640 : selCorrection p u ≤ 1/(2:ℝ)^162 := by
  unfold selCorrection
  rw [Figure5Matching.seed_count p level variant, hu]
  unfold correction
  refine le_trans (add_le_add le_rfl (min_le_left _ _)) ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, zero_div, add_zero]
  have hs := Figure5Matching.small_table p level
  have pos : (0:ℝ) ≤ 2^32 - 1 := by norm_num
  have sq : Real.sqrt ((2:ℝ)^32 * table4 p / 2^256) ≤ 1/2^181 := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) (by norm_num)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) sq) ?_
  norm_num

local notation "G" => pickGap p base u f valid (frequency640 p level variant u hu)
local notation "score" => freshScore (displayed p base) (bufferRate p) f + selCorrection p u

/-- Absolute seeded-column acceptance gap, with all selector and
frequency choices internal to the decision test. -/
theorem pick_bound640 : score ≤ (1 + 2*(u:ℝ)*G) * (2:ℝ)^(-(138.352:ℝ)) := by
  let F := frequency640 p level variant u hu
  have a := pick_bound p base u f valid F
  have b := selCorrection640 p level variant u hu
  have c := frequency640_margin p level variant u hu
  have ng := pickGap_nonneg p base u f valid F
  have extra : 0 ≤ 2 * (u:ℝ) * G := by exact mul_nonneg (by positivity) ng
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div]
  refine le_trans (add_le_add a b) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left c (add_nonneg zero_le_one extra))
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right extra))

private theorem scale (x g : ℝ)
    (he : 1 + 2 * 2^32 * g ≤ (2:ℝ)^(138.352-x)) :
    (1 + 2 * 2^32 * g) * (2:ℝ)^(-(138.352:ℝ)) ≤ 2^(-x) := by
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

private theorem round134 : (17:ℝ) ≤ (2:ℝ)^((138.352:ℝ)-134) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (125:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show ((138.352:ℝ)-134) * (125:ℕ) = ((544:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h : (17:ℕ)^125 ≤ 2^544 := by decide +kernel
  exact_mod_cast h

private theorem round126 : (4097:ℝ) ≤ (2:ℝ)^((138.352:ℝ)-126.35) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (500:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show ((138.352:ℝ)-126.35) * (500:ℕ) = ((6001:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h : (4097:ℕ)^500 ≤ 2^6001 := by decide +kernel
  exact_mod_cast h

private theorem apply_price (e x : ℝ) (he : G ≤ e)
    (h : 1 + 2 * 2^32 * e ≤ (2:ℝ)^(138.352-x)) : score ≤ (2:ℝ)^(-x) := by
  refine (pick_bound640 p level variant base u hu f valid).trans ?_
  rw [show (u:ℝ) = 2^32 by rw [hu]; norm_num]
  exact scale x G ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans h)

theorem pick134 (he : G ≤ 1/2^29) : score ≤ (2:ℝ)^(-(134:ℝ)) :=
  apply_price p level variant base u hu f valid _ _ he (le_trans (by norm_num) round134)

theorem pick126 (he : G ≤ 1/2^21) : score ≤ (2:ℝ)^(-(126.35:ℝ)) :=
  apply_price p level variant base u hu f valid _ _ he (le_trans (by norm_num) round126)

theorem pick137 (he : G ≤ 1/2^33) : score ≤ (2:ℝ)^(-(137.352:ℝ)) :=
  apply_price p level variant base u hu f valid _ _ he (by norm_num)

end
end Frodo.Security.SeedOnly.Wire
