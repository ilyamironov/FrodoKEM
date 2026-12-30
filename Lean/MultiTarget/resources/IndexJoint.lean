import IndexShared
import IndexFamily

/-! Joint statement for the standard profiles. Both the monitored execution
and the CPA advantage refer to the same indexed program. The weighted
premise refers to the original lazy cover. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {W : Type} [Fintype W] [Nonempty W]

/- Shared-table realization of the very tree measured in the joint theorem.
The source read bound applies uniformly over all expansion tables. -/
omit [Fintype W] [Nonempty W] in
theorem experiment_access (p : Profile) (u cap b a q : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (src : ∀ w seed pub, Shared.Reads b a (fun T => A (w,seed,T) pub))
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (w : W) (seed : SeedMap) (pub : Fin u → Pub p) :
    Shared.Access (b+q) (fun T => (experiment p u cap base A (w,seed,T) pub).tree) := by
  exact program_access_g p u cap (matrixFamily p (base w) seed)
      (Vector.replicate p.secBytes 0) pub (fun T => A (w,seed,T)) b a q
      (src w seed pub) (fun T => hg (w,seed,T) pub)

theorem cca_joint_indexed (p : Profile) (std : p.variant = .standard) (u cap q qF qD : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hF : ∀ x pp, Within publicF (A x pp) qF)
    (hd : ∀ x pp, Within decapsCost (A x pp) qD)
    (r : Prices) (b a raw srcT srcS : ℕ)
    (src : ∀ w seed pub, Shared.Reads b a (fun T => A (w,seed,T) pub))
    (width : ∀ x pub, SourceWidth raw (A x pub))
    (ok : gaussGame p u cap base A none = 0) (f : ℝ) (hf : 0 ≤ f)
    (hW : mean (jointSetup W p) (fun x => weighted (pke p (model p (matrixFamily p (base x.1)) x.2))
      (wire p) u cap (A x) (Lazy.analysisRows p u cap base A)) ≤ (q : ℝ)*f) :
    let B := test p u cap base A
    let E := fun x : W × Setup p => pke p (model p (matrixFamily p (base x.1)) x.2)
    (∀ x pub, (fun z => z.log.value) <$> measure (experiment p u cap base A x pub) .empty = B x pub) ∧
    (∀ x pub (z : Report (experiment p u cap base A x pub) .empty) d c, Draw.Tally z.log.path d c →
      z.calls ≤ q*u ∧ c ≤ u*cap ∧
      z.timeUsed srcT raw d + extra p r b z.calls c ≤ pricedTime p r srcT u cap b a q raw ∧
      z.spaceUsed srcS raw + r.workspace ≤ pricedSpace p r srcS u a q raw) ∧
    ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
      let M := (2 : ℝ)^(8*p.secBytes)
      let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
      advantage (gaussGame p u cap base A) ok ≤
        advantage (sharedCPA (jointSetup W p) E u cap B) legal + (q : ℝ)*f +
          (((q : ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  intro B E
  have ha (x : W × Setup p) (pub : Fin u → Pub p) : Within (fun _ => 1) (A x pub) a :=
    (src x.1 x.2.1 pub).ordinary x.2.2
  refine ⟨measured_eq p u cap base A,?_,?_⟩
  · intro x pub
    exact priced_bound p std r u cap b a q raw srcT srcS base A x pub
      (ha x pub) (hg x pub) (width x pub)
  · unfold B E
    rw [shared_eq p u cap base A]
    exact (Lazy.cca_joint_lazy p std u cap q qF qD base A hg hF hd 1 1 ok f hf hW ⟨a,ha⟩).2

end
end Frodo.Security.Figure5Matching.Resources.Indexed
