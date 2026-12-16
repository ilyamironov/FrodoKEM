import Selector.StatRisk
import Selector.StatProof
import Selector.CertPrice
import Selector.FigureCCA

/-! A numerical CCA reduction without a selection hardness assumption.
The second moment controls a selected user's decryption error, and the
shared table adds the same two corrections as in the shifted proof. -/
namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage game)
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open STChallenge (INDComp)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives Bytes)
open GHS25.Selector.Shift.Frodo (selected_joint_unshifted)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

set_option synthInstance.maxSize 10000

private theorem price_stat {q : ℕ} {a t : ℝ} (hq : q = 2^64)
    (ha : a ≤ 99/100/2^113) (ht : t ≤ 1/2^162) :
    (9:ℝ)/2^65 + 1/2^126 + q * (a+t) ≤ 1/2^49 := by
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add ha ht) (Nat.cast_nonneg q))) ?_
  rw [hq]
  norm_num

theorem weighted_stat640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives) (A : Setup p → Attacker p u)
    (budget : Counted p u q b A) (hb : b ≤ 2^96+3*2^64) (tape : Finset Bits) :
    9/2^65 + 1/2^126 + mean (setupLaw p) (fun x =>
      weighted (pke p (model p family x)) (wire p) u cap (A x) tape) ≤ 1/(2:ℝ)^49 := by
  obtain ⟨F, unshifted, bound⟩ := statistical640 p level variant u hu
  let fit := (fit640 p level variant u hu).some
  refine le_trans (add_le_add le_rfl ?_) (price_stat hq bound
    (transfer640_le p level variant u cap q b hu hc hq hb))
  refine weighted_of_fresh (by rw [hq]; positivity) budget fit (F.estimate p.n).delta ?_
  exact selected_joint_unshifted (χ:=wordLaw p) (u:=u) (B:=p.b) (L:=Cert640.grid)
    (n:=p.n) (D:=p.d) (H:=SeedMap) (Z:=Bytes 16) (V:=Buffers p)
    (makeRule p u cap q b family A tape budget fit) (fun h => design p (family h))
    (readKey p) (bufferRate p) (read_law p) (rate_bound p) F unshifted

/-- Standard FrodoKEM-640, with neither a column distinguishing
assumption nor an externally supplied failure estimate. -/
theorem cca_stat640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (table : ∀ h z, (Frodo.AlgebraicIetf.ops p (family h)).matrixSeed z = h z)
    (A : Setup p → Attacker p u) (budget : Counted p u q b A)
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p family) u cap A none = 0)
    (hb : b ≤ 2^96+3*2^64) :
    let B := selectorTest p u cap family A
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p family x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p family) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal +
        1/(2:ℝ)^49 := by
  intro B
  have result := cca_ideal640_weighted p level variant u cap q hu hc hq family table A
    (unionRows p u cap family A) (@unionRows_cover p u cap family A) budget.within hf hd ok
  generalize (max _ _ : ℝ) = lhs at result ⊢
  have rate := weighted_stat640 p level variant u cap q b hu hc hq family A budget hb
    (unionRows p u cap family A)
  generalize mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p) u cap
    (A x) (unionRows p u cap family A)) = loss at result rate
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  rw [add_assoc] at h
  exact h.trans_le (add_le_add le_rfl rate)

end
end Frodo.Security.Figure5Matching
