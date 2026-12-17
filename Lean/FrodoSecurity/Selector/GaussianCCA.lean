import Selector.DuplicateJoint
import Selector.GaussianWeight

/-! # Standard FrodoKEM-640 with shared expansion and implicit rejection

One legal CPA adversary, with the same user count and challenge cap,
works for the two Gaussian profiles and all decision-gap estimates.
The matrix environment may be a singleton or a full random table. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage game)
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open STChallenge (INDComp)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives Bytes)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

open private rows from SecurityProofs.Figure5.MatchingCCA
open private covered_union from SecurityProofs.Figure5.WeightIdeal
variable {W : Type} [Fintype W] [Nonempty W]

/-- A common row cover. No hidden setup is selected as advice. -/
def gaussRows (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) : Finset Bits :=
  Finset.univ.biUnion fun w => unionRows p u cap (matrixFamily p (base w)) (fun t => A (w,t))

def gaussGame (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) :=
  game (jointSetup W p) p (fun x => model p (matrixFamily p (base x.1)) x.2) u cap A

/-- Both the residual and the normalized CCA advantage are bounded by the bias of
the indicated CPA test plus the displayed loss. -/
def GaussianConclusion (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (ok : gaussGame p u cap base A none = 0) (loss : ℝ) : Prop :=
  let family := fun w => matrixFamily p (base w)
  let B := fun x : W × Setup p =>
    profileTest p u cap (family x.1) (fun s => A (x.1,s)) (gaussRows p u cap base A) x.2
  let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
  ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
    max (mean (jointSetup W p) (fun x => residual (E x) (wire p) u cap (A x)))
        (advantage (gaussGame p u cap base A) ok) <
      advantage (sharedCPA (jointSetup W p) E u cap B) legal + loss

def GaussianTests (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (budget : ∀ w, Counted p u q b (fun x => A (w,x))) :=
  Gaussian.mixedTest
    (gaussRule p level variant u cap q b hu base A budget (gaussRows p u cap base A))
    (gaussDesign p base) (wordLaw p)

theorem cca_gaussian640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : gaussGame p u cap base A none = 0) (hb : b ≤ 2^96+3*2^64)
    {d c : ℕ} {B l e : ℝ} (hp : Gaussian.profile d c B l) (he : 0 ≤ e)
    (gaps : Gaussian.JointGaps
      (gaussRule p level variant u cap q b hu base A budget (gaussRows p u cap base A))
      (gaussDesign p base) (gaussGen p base) (wordLaw p) d c e) :
    GaussianConclusion p u cap base A ok
      (7/2^65 + 1/2^126 + Gaussian.factor B l e / 2^(74.352:ℝ)) := by
  let family := fun w => matrixFamily p (base w)
  have cover : ∀ x : W × Setup p,
      rows (pke p (model p (family x.1) x.2)) (wire p) u cap (A x) ⊆ gaussRows p u cap base A :=
    fun x => Finset.Subset.trans (unionRows_cover p u cap (family x.1) (fun t => A (x.1,t)) x.2)
      (covered_union (fun w => unionRows p u cap (family w) (fun t => A (w,t))) x.1)
  have result := cca_joint640_weighted_tight p level variant u cap q hu hc hq family A
    (gaussRows p u cap base A) cover (fun x => (budget x.1).within x.2) hf hd ok
  have cost := weighted_gaussian640 p level variant u cap q b hu hc hq base A budget hb
    (gaussRows p u cap base A) hp he gaps
  obtain ⟨legal,h⟩ := result
  refine ⟨legal,?_⟩
  rw [jointSetup_mean p (fun x => weighted (pke p (model p (family x.1) x.2))
    (wire p) u cap (A x) (gaussRows p u cap base A)), add_assoc] at h
  exact h.trans_le (add_le_add le_rfl (add_le_add le_rfl cost))

end
end Frodo.Security.Figure5Matching
