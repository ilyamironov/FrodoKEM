import Selector.ColumnSelection
import Selector.ColumnPrice
import Selector.CertSampler
import Selector.CertPrice
import Selector.StatCCA

/-! Classical Figure 5, implicit rejection, standard FrodoKEM-640.
The reduction charges the actual advantage of one ordinary seeded
column test. Only the last corollary assumes a numerical gap. -/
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


def selectorGap640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (base : Primitives)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A) : ℝ :=
  columnAdvantage base (selector640 p level variant u cap q b hu (matrixFamily p base) A budget)
    (frequency640 p level variant u hu)

theorem column_charge640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (hb : b ≤ 2^96+3*2^64) (e : ℝ) (he : 0 ≤ e) :
    (q:ℝ) * selectionBound p u cap q b e ((frequency640 p level variant u hu).estimate p.n).delta
      ≤ 1/2^(74.352:ℝ) + e/2^(41.352:ℝ) := by
  have ht : 0 ≤ transferCost p u cap q b := by
    have hn : 0 ≤ table4 p := by unfold table4; positivity
    have pos : (0:ℝ) ≤ (u:ℝ) - 1 := by rw [hu]; norm_num
    unfold transferCost GHS25.Selector.ClassicalAccess.correction
    positivity
  have h := (add_le_add (le_refl _) (transfer640_le p level variant u cap q b hu hc hq hb)).trans
    (frequency640_margin p level variant u hu)
  unfold selectionBound
  rw [show (q:ℝ) = 2^64 by rw [hq]; norm_num, show (u:ℝ) = 2^32 by rw [hu]; norm_num]
  exact column_charge he ht h

/-- The same CPA distinguisher works for both bounds, for every gap
of the induced test. User count and per-user challenge cap are preserved. -/
theorem cca_column640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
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
        min (1/2^49) (columnLoss (selectorGap640 p level variant u cap q b hu base A budget)) := by
  intro B
  let family := matrixFamily p base
  have result := cca_ideal640_weighted p level variant u cap q hu hc hq family
    (matrixFamily_table p base) A (unionRows p u cap family A)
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
  exact h.trans_le (add_le_add le_rfl (le_min stat (add_le_add le_rfl (rate.trans cost))))

/-- A single acceptance gap at most 2^(-32) suffices for the rounded loss. -/
theorem cca_column640_bits (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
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
        1/(2:ℝ)^(61.829:ℝ) := by
  intro B
  have result := cca_column640 p level variant u cap q b hu hc hq base A budget hf hd ok hb
  generalize (max _ _ : ℝ) = lhs at result ⊢
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  exact h.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (columnLoss_le small)))

end
end Frodo.Security.Figure5Matching
