import LazyTest

/-! The classical joint theorem with on-demand sampling. The enlarged
set in the weighted premise is used only to state the finite average. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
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

open private rows from SecurityProofs.Figure5.MatchingCCA
open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private profile_rows from SecurityProofs.Figure5.ResidualProfile
open private covered_union from SecurityProofs.Figure5.WeightIdeal
open private joint_le from Selector.DuplicateJoint

open private compact_profile compact_advantage_bounds from ClassicalCompact

variable {W : Type} [Fintype W] [Nonempty W]

def experiment (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :=
  program (pke p (model p (matrixFamily p (base x.1)) x.2)) (wire p)
    (Vector.replicate p.secBytes 0 : Field p) u cap (A x) (parseRow p) pub

def test (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :=
  run (experiment p u cap base A x pub) []

def analysisRows (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) :=
  gaussRows p u cap base A ∪
    Finset.univ.biUnion fun x => Finset.univ.biUnion fun pub =>
      addresses (experiment p u cap base A x pub)

theorem shared_eq (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) :
    let family := fun w => matrixFamily p (base w)
    let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
    let b := analysisRows p u cap base A
    sharedCPA (jointSetup W p) E u cap (test p u cap base A) =
      sharedCPA (jointSetup W p) E u cap (fun x : W × Setup p =>
        profileTest p u cap (family x.1) (fun s => A (x.1,s)) b x.2) := by
  intro family E b
  unfold sharedCPA NoiseMixture.mixture
  apply congrArg (PMF.bind (jointSetup W p))
  funext x
  apply game_eq (E x) (wire p) (Vector.replicate p.secBytes 0 : Field p)
    u cap (A x) (parseRow p) (parseRow_ok p) b
  intro pub
  exact Finset.Subset.trans
    (covered_union (fun pp => addresses (experiment p u cap base A x pp)) pub)
    (Finset.Subset.trans (covered_union
      (fun y => Finset.univ.biUnion fun pp => addresses (experiment p u cap base A y pp)) x)
      Finset.subset_union_right)

/-- The classical bound with the demand-driven CPA test. All the address sets
in analysisRows disappear from the program. -/
theorem cca_joint_lazy (p : Profile) (std : p.variant = .standard) (u cap q qF qD : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hF : ∀ x pp, Within publicF (A x pp) qF)
    (hd : ∀ x pp, Within decapsCost (A x pp) qD)
    (price width : ℕ)
    (ok : gaussGame p u cap base A none = 0) (f : ℝ) (hf : 0 ≤ f)
    (hW : mean (jointSetup W p) (fun x => weighted (pke p (model p (matrixFamily p (base x.1)) x.2))
      (wire p) u cap (A x) (analysisRows p u cap base A)) ≤ (q : ℝ)*f)
    (budget : {a : ℕ // ∀ x pp, Within (fun _ => 1) (A x pp) a} :=
      ⟨sourceSteps p u A, sourceSteps_bound p u A⟩) :
    let n := 5*budget.val+1
    let family := fun w => matrixFamily p (base w)
    let B := test p u cap base A
    let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
    (∀ x pub, Checked price (experiment p u cap base A x pub) [] (work price n) n ∧
      width*n + width ≤ space width n) ∧
    ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
      let M := (2 : ℝ)^(8*p.secBytes)
      let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
      advantage (gaussGame p u cap base A) ok ≤
        advantage (sharedCPA (jointSetup W p) E u cap B) legal + (q : ℝ)*f +
          (((q : ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  intro n family B E
  refine ⟨fun x pub => run_checked price width _ n
    (program_bound (E x) (wire p) (Vector.replicate p.secBytes 0 : Field p)
      u cap (A x) (parseRow p) pub budget.val (budget.property x pub)), ?_⟩
  unfold B
  rw [shared_eq p u cap base A]
  have cover : ∀ x : W × Setup p, rows (E x) (wire p) u cap (A x) ⊆ analysisRows p u cap base A :=
    fun x => Finset.Subset.trans (unionRows_cover p u cap (family x.1) (fun t => A (x.1,t)) x.2)
      (Finset.Subset.trans (covered_union (fun w => unionRows p u cap (family w) (fun t => A (w,t))) x.1)
        Finset.subset_union_left)
  obtain ⟨legal, full⟩ := cca_shared_weighted (jointSetup W p) E (wire p)
    (fun x => Figure5Profile.key_total p _) (Vector.replicate p.secBytes 0 : Field p) rfl
    (profile_binding p) (profile_rows p) (fun e => Figure5G2Collision.profile_pair_eq p e)
    (Figure5PriorInputs.profile_binds p) u cap q qF qD A (analysisRows p u cap base A) cover hg hF hd ok
  have dup : mean (jointSetup W p) (fun x => duplicate (E x) (wire p) u) ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) :=
    joint_le p _ _ (fun w => mean_duplicate_tight p (family w) u)
  have spread : mean (jointSetup W p) (fun x => meanSpread (E x) u) ≤
      seedMass p + 1 / (2 : ℝ)^exceptionBits p :=
    joint_le p _ _ (fun w => overallSpread_le p (family w) u)
  refine ⟨legal, ?_⟩
  exact compact_profile p std u cap q qF qD _ _ f _ _ _ (compact_advantage_bounds _ ok).2
    (compact_advantage_bounds _ legal).1 hf dup hW spread (max_le_iff.mp full).2

end
end Frodo.Security.Figure5Matching.Resources.Lazy
