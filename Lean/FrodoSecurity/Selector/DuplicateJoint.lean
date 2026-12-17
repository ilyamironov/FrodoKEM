import Selector.DuplicateCCA

/-! One multi-target CPA test for a joint public setup. Averaging over
a further uniform table precedes taking the distinguishing advantage,
so the distinguisher needs no advice depending on that table. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage game)
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open STChallenge (INDComp)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

open private rows from SecurityProofs.Figure5.MatchingCCA
open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private profile_rows profile_cost from SecurityProofs.Figure5.ResidualProfile

open private price_tight from Selector.DuplicateCCA

/-- Sample the public matrix environment independently of the master
seed map and the shared key and encryption tapes. -/
def jointSetup (W : Type) [Fintype W] [Nonempty W] (p : Profile) : PMF (W × Setup p) :=
  (PMF.uniformOfFintype W).bind fun w => (setupLaw p).map fun t => (w,t)

theorem jointSetup_mean {W : Type} [Fintype W] [Nonempty W] (p : Profile) (f : W × Setup p → ℝ) :
    mean (jointSetup W p) f =
      DeferredSampling.mean (fun w : W => mean (setupLaw p) (fun t => f (w,t))) := by
  have product {X Y : Type} [Fintype X] [Nonempty X] (μ : PMF Y) (x : X) (y : Y) :
      ((PMF.uniformOfFintype X).bind fun a => μ.map fun b => (a,b)) (x,y) =
        (Fintype.card X : ℝ≥0∞)⁻¹ * μ y := by
    rw [PMF.bind_apply, tsum_eq_single x, PMF.uniformOfFintype_apply]
    · simp [PMF.map_apply]
    · intro h ne
      simp [PMF.map_apply, Ne.symm ne]
  have atom (g : W) (T : Setup p) :
      jointSetup W p (g,T) = (Fintype.card W : ℝ≥0∞)⁻¹ * setupLaw p T :=
    product (setupLaw p) g T
  unfold mean DeferredSampling.mean
  rw [Fintype.sum_prod_type]
  simp only [atom, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_assoc, ← Finset.mul_sum, div_eq_inv_mul]


private theorem joint_le {W : Type} [Fintype W] [Nonempty W] (p : Profile) (f : W × Setup p → ℝ)
    (b : ℝ) (h : ∀ w, mean (setupLaw p) (fun t => f (w,t)) ≤ b) : mean (jointSetup W p) f ≤ b := by
  rw [jointSetup_mean]
  exact (DeferredSampling.mean_le _ _ h).trans_eq (DeferredSampling.mean_const b)

/-- The weighted Figure 5 theorem with an arbitrary extra uniform
public environment. The same oracle cover works at every setup. -/
theorem cca_joint640_weighted_tight {W : Type} [Fintype W] [Nonempty W]
    (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : W → SeedMap → Primitives)
    (A : W × Setup p → Attacker p u)
    (b : Finset Bits) (cover : ∀ x : W × Setup p, rows (pke p (model p (family x.1) x.2)) (wire p) u cap (A x) ⊆ b)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hf : ∀ x pp, Within publicF (A x pp) q)
    (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (jointSetup W p) p (fun x => model p (family x.1) x.2) u cap A none = 0) :
    let B := fun x : W × Setup p => profileTest p u cap (family x.1) (fun s => A (x.1,s)) b x.2
    ∃ (legal : sharedCPA (jointSetup W p) (fun x => pke p (model p (family x.1) x.2)) u cap B none = 0),
    max (mean (jointSetup W p) (fun x => residual (pke p (model p (family x.1) x.2)) (wire p) u cap (A x)))
        (advantage (game (jointSetup W p) p (fun x => model p (family x.1) x.2) u cap A) ok) <
      advantage (sharedCPA (jointSetup W p) (fun x => pke p (model p (family x.1) x.2)) u cap B) legal +
      (7/2^65 + 1/2^126) + mean (jointSetup W p) (fun x => weighted (pke p (model p (family x.1) x.2)) (wire p) u cap (A x) b) := by
  intro B
  obtain ⟨legal,h⟩ := cca_shared_weighted (jointSetup W p) (fun x => pke p (model p (family x.1) x.2)) (wire p)
    (fun x => Figure5Profile.key_total p _) (Vector.replicate p.secBytes 0 : Field p) rfl
    (profile_binding p) (profile_rows p) (fun e => Figure5G2Collision.profile_pair_eq p e)
    (Figure5PriorInputs.profile_binds p) u cap q q q A b cover hg hf hd ok
  have spread : mean (jointSetup W p) (fun x => meanSpread (pke p (model p (family x.1) x.2)) u) ≤
      seedMass p + 1 / (2 : ℝ)^exceptionBits p :=
    joint_le p _ _ (fun w => overallSpread_le p (family w) u)
  have seed : 8*p.seedSEBytes = 256 := by
    simp [Profile.seedSEBytes, Profile.secBytes, Profile.b, level, variant]
  have exc : exceptionBits p = 9600 := by simp [exceptionBits,level,variant]
  rw [seedMass, seed, exc] at spread
  refine ⟨legal,?_⟩
  have dup : mean (jointSetup W p) (fun x => duplicate (pke p (model p (family x.1) x.2)) (wire p) u) ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) :=
    joint_le p _ _ (fun w => mean_duplicate_tight p (family w) u)
  have gamma : Spreadness.gamma (SamplerLaw.level p) = 10240 := by
    rw [← gamma_split p, seed, exc]
  rw [seedMass, seed, gamma] at dup
  have small := profile_cost p level variant u cap q hu hc hq
  generalize mean (jointSetup W p) (fun x => duplicate (pke p (model p (family x.1) x.2)) (wire p) u) = cost at dup h
  generalize mean (jointSetup W p) (fun x => meanSpread (pke p (model p (family x.1) x.2)) u) = t at spread h
  generalize mean (jointSetup W p) (fun x => weighted (pke p (model p (family x.1) x.2)) (wire p) u cap (A x) b) = r at h ⊢
  generalize overhead u (u*cap) q q q (Fintype.card (Field p)) (Fintype.card (Salt p))
      (Fintype.card (Field p)) (Fintype.card (Field p)) = a at h small
  unfold game
  generalize (max _ _ : ℝ) = lhs at h ⊢
  exact price_tight hu hq small dup spread h

end
end Frodo.Security.Figure5Matching
