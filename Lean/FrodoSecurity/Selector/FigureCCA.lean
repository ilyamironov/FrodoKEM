import Selector.FigureSelection
import Selector.FigurePrice
import SecurityProofs.Figure5.WeightIdeal

/-! Standard FrodoKEM-640 with implicit rejection. The two gap assumptions
are for the public rule derived from the original adversary. All normalized
advantages use a single common bit and the same user and challenge caps. -/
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

variable {grid : ℕ}

/-- A uniform padded G₂ slot of the public simulation. Its tape covers
all setup choices, including the actual expansion table. -/
def selector640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) (hu : u = 2^32) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A) : SeedMap → PublicRule p u :=
  makeRule p u cap q b family A (unionRows p u cap family A) budget
    (fit640 p level variant u hu).some

private theorem combine {x y a s t : ℝ} (h : x < y + a + s) (hs : s ≤ t) :
    x < y + (a + t) := by
  rw [← add_assoc]
  exact h.trans_le (add_le_add le_rfl hs)

/-- Symbolic form with arbitrary expansion budget, certificate and gap. -/
theorem cca_selector640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (table : ∀ h z, (Frodo.AlgebraicIetf.ops p (family h)).matrixSeed z = h z)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A)
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p family) u cap A none = 0)
    (F : FrequencyData p u grid) (e : ℝ)
    (gaps : ColumnBounds p u family (selector640 p level variant u cap q b hu family A budget) F e) :
    let B := selectorTest p u cap family A
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p family x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p family) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal +
        ((9/2^65 + 1/2^126) + (q:ℝ) * selectionBound p u cap q b e (F.estimate p.n).delta) := by
  intro B
  have within := budget.within
  have result := cca_ideal640_weighted p level variant u cap q hu hc hq family table A
    (unionRows p u cap family A) (@unionRows_cover p u cap family A) within hf hd ok
  generalize (max _ _ : ℝ) = lhs at result ⊢
  have rate := weighted_selection (cap:=cap) (family:=family) (tape:=unionRows p u cap family A)
    (by rw [hq]; positivity : 0 < q) budget (fit640 p level variant u hu).some F e gaps
  generalize mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p) u cap
    (A x) (unionRows p u cap family A)) = loss at result rate
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  exact combine h rate

/-- Conditional numerical consequence. The one-column gap, frequency
estimate and adversarial expansion cap are separate hypotheses. The
decimal exponent is rounded down by a rational power comparison. -/
theorem cca_selector640_bits (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (table : ∀ h z, (Frodo.AlgebraicIetf.ops p (family h)).matrixSeed z = h z)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A)
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p family) u cap A none = 0)
    (F : FrequencyData p u grid) (e : ℝ)
    (gaps : ColumnBounds p u family (selector640 p level variant u cap q b hu family A budget) F e)
    (hb : b ≤ 2^96+3*2^64) (he : e ≤ 1/2^33) (ha : (F.estimate p.n).delta ≤ 1/2^138) :
    let B := selectorTest p u cap family A
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p family x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p family) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal +
        1/(2:ℝ)^(61.82:ℝ) := by
  intro B
  have result := cca_selector640 p level variant u cap q b hu hc hq family table
    A budget hf hd ok F e gaps
  generalize (max _ _ : ℝ) = lhs at result ⊢
  obtain ⟨legal,h⟩ := result
  have pos := (F.estimate p.n).delta_nonneg (by positivity)
  refine ⟨legal,?_⟩
  apply h.trans_le
  apply add_le_add le_rfl
  exact (price640 p level variant u cap q b hu hc hq hb e (F.estimate p.n).delta he ha pos).le

end
end Frodo.Security.Figure5Matching
