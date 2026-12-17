import Selector.DuplicateCCA
import Selector.ColumnCCA

/-! The single mixed DLWE column theorem with the tighter duplicate-key
charge. The coefficient of the DLWE gap and the CPA test are unchanged. -/
namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage game)
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open STChallenge (INDComp)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

set_option exponentiation.threshold 400 in
private theorem user_round {r : ℝ} {u g : ℕ} (hu : u = 2^32) (hg : 288 ≤ g)
    (h : r ≤ (u.choose 2 : ℝ) * (1/2^256 + 1/2^g)) : r < 1/2^193 := by
  have tiny : (1:ℝ)/2^g ≤ 1/2^288 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hg)
  have upper : (u.choose 2 : ℝ) * (1/2^256 + 1/2^288) < 1/2^193 := by
    rw [hu, Nat.choose_two_right]
    norm_num
  have bound := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((1:ℝ)/2^256)) tiny)
    (Nat.cast_nonneg (α:=ℝ) (u.choose 2))
  exact h.trans_lt (bound.trans_lt upper)

/-- The exact user pair count saves one further bit over the coarse
bound obtained by replacing each pair's cost by twice the seed mass. -/
theorem mean_duplicate640_lt (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (family : SeedMap → Primitives) (u : ℕ) (hu : u = 2^32) :
    mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) <
      1/2^193 := by
  have seed : 8*p.seedSEBytes = 256 := by
    simp [Profile.seedSEBytes, Profile.secBytes, Profile.b, level, variant]
  have h := mean_duplicate_tight p family u
  rw [seedMass, seed] at h
  generalize mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) = m at h ⊢
  have big : 288 ≤ Spreadness.gamma (SamplerLaw.level p) := by
    simp [Spreadness.gamma,SamplerLaw.level,level]
  exact user_round hu big h

def columnLossTight (e : ℝ) : ℝ :=
  (7:ℝ)/2^65 + 1/2^126 + (1/2^(74.352:ℝ) + e/2^(41.352:ℝ))

private theorem round_tight :
    (1752:ℝ)/1000 ≤ (2:ℝ)^(0.81:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (100:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.81:ℝ) * (100:ℕ) = ((81:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_pow,
      div_le_iff₀ (by positivity)]
  have chk : (1752:ℕ)^100 ≤ 2^81 * 1000^100 := by decide +kernel
  exact_mod_cast chk

theorem columnLossTight_le {e : ℝ} (he : e ≤ 1/2^32) :
    columnLossTight e ≤ 1/2^(62.19:ℝ) := by
  have a : 1/(2:ℝ)^(74.352:ℝ) ≤ 1/2^74 := by
    rw [← Real.rpow_natCast (2:ℝ) 74]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have b : e/(2:ℝ)^(41.352:ℝ) ≤ (1/2^32)/2^41 := by
    refine le_trans (div_le_div_of_nonneg_right he (by positivity)) ?_
    rw [← Real.rpow_natCast (2:ℝ) 41]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  unfold columnLossTight
  refine le_trans (add_le_add le_rfl (add_le_add a b)) ?_
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^63 by positivity)
  rw [← mul_div_assoc, mul_one, ← Real.rpow_natCast (2:ℝ) 63,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    show ((63:ℕ):ℝ) - 62.19 = 0.81 by norm_num]
  exact le_trans (by norm_num) round_tight

/-- The same CPA distinguisher works for both bounds, for every gap
of the induced test. User count and per-user challenge cap are preserved. -/
theorem cca_column640_tight (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : Primitives)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A)
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p (matrixFamily p base)) u cap A none = 0)
    (hb : b ≤ 2^96+3*2^64) :
    let B := selectorTest p u cap (matrixFamily p base) A
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p (matrixFamily p base) x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p (matrixFamily p base) x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p (matrixFamily p base)) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p (matrixFamily p base) x)) u cap B) legal +
        min (1/2^49) (columnLossTight (selectorGap640 p level variant u cap q b hu base A budget)) := by
  intro B
  let family := matrixFamily p base
  have result := cca_ideal640_weighted_tight p level variant u cap q hu hc hq family
    A (unionRows p u cap family A)
    (@unionRows_cover p u cap family A) budget.within hf hd ok
  generalize (max _ _ : ℝ) = lhs at result ⊢
  have rate := weighted_column (cap:=cap) (tape:=unionRows p u cap family A) base
    (by rw [hq]; positivity : 0 < q) budget (fit640 p level variant u hu).some
    (frequency640 p level variant u hu)
  dsimp only at rate
  have cost := column_charge640 p level variant u cap q b hu hc hq hb
    (selectorGap640 p level variant u cap q b hu base A budget)
    (columnAdvantage_nn base (selector640 p level variant u cap q b hu family A budget)
      (frequency640 p level variant u hu))
  have stat := weighted_stat640 p level variant u cap q b hu hc hq family A budget hb
    (unionRows p u cap family A)
  generalize mean (setupLaw p) (fun x => weighted (pke p (model p (matrixFamily p base) x)) (wire p) u cap
    (A x) (unionRows p u cap family A)) = loss at result rate stat
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  rw [add_assoc] at h
  have cheaper : (7:ℝ)/2^65 + 1/2^126 ≤ 9/2^65 + 1/2^126 := by norm_num
  exact h.trans_le (add_le_add le_rfl (le_min ((add_le_add cheaper le_rfl).trans stat)
    (add_le_add le_rfl (rate.trans cost))))

/-- A single acceptance gap at most 2^(-32) suffices for the rounded loss. -/
theorem cca_column640_tight_bits (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : Primitives)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A)
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p (matrixFamily p base)) u cap A none = 0)
    (hb : b ≤ 2^96+3*2^64)
    (small : selectorGap640 p level variant u cap q b hu base A budget ≤ 1/2^32) :
    let B := selectorTest p u cap (matrixFamily p base) A
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p (matrixFamily p base) x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p (matrixFamily p base) x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p (matrixFamily p base)) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p (matrixFamily p base) x)) u cap B) legal +
        1/(2:ℝ)^(62.19:ℝ) := by
  intro B
  have result := cca_column640_tight p level variant u cap q b hu hc hq base A budget hf hd ok hb
  generalize (max _ _ : ℝ) = lhs at result ⊢
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  exact h.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (columnLossTight_le small)))

end
end Frodo.Security.Figure5Matching
