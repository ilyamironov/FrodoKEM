import ClassicalProfile
import ClassicalCompact

/-! The CPA test of the joint classical reduction with its resource bound. -/
namespace Frodo.Security.Figure5Matching.Resources
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage)
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

open private covered_union from SecurityProofs.Figure5.WeightIdeal

variable {W : Type} [Fintype W] [Nonempty W]

/-- The cover of the literal tape includes every derivation address.
This is a property of this representation. -/
theorem gaussRows_floor (p : Profile) (std : p.variant = .standard) (u cap : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u) :
    (2 : ℕ)^(8*p.secBytes*4) ≤ (gaussRows p u cap base A).card := by
  let w := Classical.choice (inferInstance : Nonempty W)
  exact cover_floor p std u cap (matrixFamily p (base w)) (fun t => A (w,t)) _
    (covered_union (fun v => unionRows p u cap (matrixFamily p (base v)) (fun t => A (v,t))) w)

/-- Joint advantage statement for the metered CPA program. By default
the source step budget is computed from the finite strategy trees. -/
theorem cca_joint_resources (p : Profile) (std : p.variant = .standard) (u cap q qF qD : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hF : ∀ x pp, Within publicF (A x pp) qF)
    (hd : ∀ x pp, Within decapsCost (A x pp) qD)
    (prices : Prices)
    (ok : gaussGame p u cap base A none = 0) (f : ℝ) (hf : 0 ≤ f)
    (hW : mean (jointSetup W p) (fun x => weighted (pke p (model p (matrixFamily p (base x.1)) x.2))
      (wire p) u cap (A x) (gaussRows p u cap base A)) ≤ (q : ℝ)*f)
    (budget : {a : ℕ // ∀ x pp, Within (fun _ => 1) (A x pp) a} :=
      ⟨sourceSteps p u A, sourceSteps_bound p u A⟩) :
    let steps := budget.val
    let b := gaussRows p u cap base A
    let family := fun w => matrixFamily p (base w)
    let code := fun x : W × Setup p =>
      profileScript p u cap (family x.1) (fun s => A (x.1,s)) b x.2 prices q qD steps
    let B := fun (x : W × Setup p) (pub : Fin u → Pub p) => erase cpa (code x pub)
    let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
    let lim := limits u cap q qD steps b
    (∀ x pub, Within (requestFee prices cap) (A x pub) (prices.controlTime cap steps qD) ∧
      Safe (code x pub) (prices.time lim) (prices.space lim) (u*cap) (qD*q)) ∧
    ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
      let M := (2 : ℝ)^(8*p.secBytes)
      let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
      advantage (gaussGame p u cap base A) ok ≤
        advantage (sharedCPA (jointSetup W p) E u cap B) legal + (q : ℝ)*f +
          (((q : ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  intro steps b family code B E lim
  have resource := fun (x : W × Setup p) (pub : Fin u → Pub p) =>
    profile_resources p u cap (family x.1) (fun s => A (x.1,s)) b x.2 prices q qD steps
      (hg x) (hd x) (budget.property x) pub
  refine ⟨fun x pub => (resource x pub).2, ?_⟩
  have same : B = (fun x : W × Setup p =>
      profileTest p u cap (family x.1) (fun s => A (x.1,s)) b x.2) :=
    funext fun x => funext fun pub => (resource x pub).1
  rw [same]
  exact cca_joint_compact p std u cap q qF qD base A hg hF hd ok f hf hW

end
end Frodo.Security.Figure5Matching.Resources
