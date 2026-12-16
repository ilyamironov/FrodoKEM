import Selector.CertSampler
import Selector.CertPrice
import Selector.FigureCCA

/-! Standard FrodoKEM-640 with the exact IETF sampler. The numerical
input to the selector theorem is now discharged for both generators. -/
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

/-- Round the total upward using a rational comparison of thousandth
powers. Weakening the failure charge to 2^(-73) already suffices. -/
private theorem round_certified :
    (9:ℝ)/2^65 + 1/2^126 + 1/2^(73.352:ℝ) ≤ 1/2^(61.829:ℝ) := by
  have fail : 1/(2:ℝ)^(73.352:ℝ) ≤ 1/2^73 := by
    rw [← Real.rpow_natCast (2:ℝ) 73]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h : (4611:ℝ)/4096 ≤ (2:ℝ)^(0.171:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (1000:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.171:ℝ) * (1000:ℕ) = ((171:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_pow,
      div_le_iff₀ (by positivity)]
    have chk : (4611:ℕ)^1000 ≤ 2^171 * 4096^1000 := by decide +kernel
    exact_mod_cast chk
  refine le_trans (add_le_add le_rfl fail) ?_
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^62 by positivity)
  rw [← mul_div_assoc, mul_one, ← Real.rpow_natCast (2:ℝ) 62,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    show ((62:ℕ):ℝ) - 61.829 = 0.171 by norm_num]
  exact le_trans (by norm_num) h

/-- The full correctness charge, with both shared-table corrections
and the exact Frodo-640 sampler, under the stated column gap cap. -/
theorem failure_charge640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (hb : b ≤ 2^96+3*2^64) (e : ℝ) (he : e ≤ 1/2^33) :
    (q:ℝ) * selectionBound p u cap q b e ((frequency640 p level variant u hu).estimate p.n).delta
      ≤ 1/(2:ℝ)^(73.352:ℝ) :=
  selected_price640 p level variant u cap q b hu hc hq hb e _ he
    (frequency640_margin p level variant u hu)
    (((frequency640 p level variant u hu).estimate p.n).delta_nonneg (by positivity))

/-- No numerical certificate is assumed. The one-column gaps refer to
the concrete plain and shifted tests built from the public simulation. -/
theorem cca_selector640_certified (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (table : ∀ h z, (Frodo.AlgebraicIetf.ops p (family h)).matrixSeed z = h z)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A)
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p family) u cap A none = 0)
    (e : ℝ)
    (gaps : ColumnBounds p u family (selector640 p level variant u cap q b hu family A budget)
      (frequency640 p level variant u hu) e)
    (hb : b ≤ 2^96+3*2^64) (he : e ≤ 1/2^33) :
    let B := selectorTest p u cap family A
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p family x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p family) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal +
        1/(2:ℝ)^(61.829:ℝ) := by
  intro B
  have result := cca_selector640 p level variant u cap q b hu hc hq family table
    A budget hf hd ok (frequency640 p level variant u hu) e gaps
  generalize (max _ _ : ℝ) = lhs at result ⊢
  have cost := failure_charge640 p level variant u cap q b hu hc hq hb e he
  generalize (q:ℝ) * selectionBound p u cap q b e
    ((frequency640 p level variant u hu).estimate p.n).delta = loss at result cost
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  exact h.trans_le (add_le_add le_rfl ((add_le_add le_rfl cost).trans round_certified))

end
end Frodo.Security.Figure5Matching
