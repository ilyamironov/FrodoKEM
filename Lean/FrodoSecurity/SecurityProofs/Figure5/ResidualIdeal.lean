import SecurityProofs.Figure5.ResidualShared
import SecurityProofs.Figure5.ResidualSetup
import SecurityProofs.Figure5.ResidualFailure
import SecurityProofs.Figure5.ResidualSpread

/-! Standard FrodoKEM-640 with one shared matrix-seed hash and one shared
tagged expansion table. The worst-user failure term is kept separate so
that any improvement to its bound can be substituted directly. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage game)
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open STChallenge (INDComp)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

def model (p : Profile) (family : SeedMap → Primitives) (x : Setup p) : Primitives :=
  primitives p (family x.1) x.2

def overallFailure (p : Profile) (family : SeedMap → Primitives) (u : ℕ) : ℝ :=
  mean (setupLaw p) fun x => meanFailure (pke p (model p family x)) u

theorem overallFailure_le (p : Profile) (family : SeedMap → Primitives) (u : ℕ) :
    overallFailure p family u ≤ (u : ℝ) * table4 p := by
  unfold overallFailure
  rw [setup_mean]
  apply le_trans _ (DeferredSampling.mean_const (X:=SeedMap) _).le
  exact DeferredSampling.mean_le _ _ fun g => meanFailure_ideal p (family g) u

theorem overallSpread_le (p : Profile) (family : SeedMap → Primitives) (u : ℕ) :
    mean (setupLaw p) (fun x => meanSpread (pke p (model p family x)) u) ≤
      seedMass p + 1 / (2 : ℝ)^exceptionBits p := by
  rw [setup_mean]
  apply le_trans _ (DeferredSampling.mean_const (X:=SeedMap) _).le
  exact DeferredSampling.mean_le _ _ fun g => meanSpread_ideal p (family g) u

/-- Fully internal union bound for the error contribution at this budget. -/
theorem failure_cost640 (p : Profile) (level : p.level = .l640)
    (family : SeedMap → Primitives) (u q : ℕ) (hu : u = 2^32) (hq : q = 2^64) :
    (q : ℝ) * overallFailure p family u ≤ (2 : ℝ)^(-42.7 : ℝ) := by
  apply (mul_le_mul_of_nonneg_left (overallFailure_le p family u) (Nat.cast_nonneg q)).trans_eq
  simp only [hu,hq,Nat.cast_pow,Nat.cast_ofNat,table4,SamplerLaw.level,level,FailureBounds.failureTenths]
  rw [← Real.rpow_natCast (2:ℝ) 64, ← Real.rpow_natCast (2:ℝ) 32,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  norm_num

private theorem price {x y a b c t : ℝ} {u q : ℕ} (hu : u = 2^32) (hq : q = 2^64)
    (ha : a < 7/2^65 + 1/2^127) (hb : b ≤ (u.choose 2 : ℝ) * (2/2^128))
    (ht : t ≤ 1/2^256 + 1/2^9600) (h : x ≤ y + a + b + c + (q : ℝ)*t) :
    x < y + (9/2^65 + 1/2^126) + c := by
  have tiny : (1:ℝ)/2^9600 ≤ 1/2^256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (by decide : 256 ≤ (9600:ℕ)))
  have ht' := ht.trans (add_le_add (le_refl _) tiny)
  rw [hu, Nat.choose_two_right] at hb
  rw [hq] at h
  norm_num at ha hb h ht' ⊢
  linarith only [ha,hb,h,ht']

open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private profile_rows profile_cost from SecurityProofs.Figure5.ResidualProfile

/-- Probability reduction for implicit rejection with the literal Figure 5
hash inputs. Both sides use the same setup and the same challenge caps. -/
theorem cca_ideal640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (table : ∀ g z, (Frodo.AlgebraicIetf.ops p (family g)).matrixSeed z = g z)
    (A : Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hf : ∀ x pp, Within publicF (A x pp) q)
    (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p family) u cap A none = 0) :
    let B := fun x => eventTest (pke p (model p family x)) (wire p)
      (Vector.replicate p.secBytes 0 : Field p) u cap (A x)
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p family x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p family) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal +
      (9/2^65 + 1/2^126) + (q : ℝ) * overallFailure p family u := by
  intro B
  obtain ⟨legal,h⟩ := cca_shared (setupLaw p) (fun x => pke p (model p family x)) (wire p)
    (fun x => Figure5Profile.key_total p _) (Vector.replicate p.secBytes 0 : Field p) rfl
    (profile_binding p) (profile_rows p) (fun e => Figure5G2Collision.profile_pair_eq p e)
    (Figure5PriorInputs.profile_binds p) u cap q q q A hg hf hd ok
  have spread := overallSpread_le p family u
  have seed : 8*p.seedSEBytes = 256 := by
    simp [Profile.seedSEBytes, Profile.secBytes, Profile.b, level, variant]
  have exc : exceptionBits p = 9600 := by simp [exceptionBits,level,variant]
  rw [seedMass, seed, exc] at spread
  refine ⟨legal,?_⟩
  have dup : mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) ≤
      (u.choose 2 : ℝ) * (2/2^128) := mean_seed_cost p family table u
  have small := profile_cost p level variant u cap q hu hc hq
  generalize mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) = b at dup h
  generalize mean (setupLaw p) (fun x => meanSpread (pke p (model p family x)) u) = t at spread h
  unfold overallFailure
  generalize mean (setupLaw p) (fun x => meanFailure (pke p (model p family x)) u) = r at h ⊢
  generalize overhead u (u*cap) q q q (Fintype.card (Field p)) (Fintype.card (Salt p))
      (Fintype.card (Field p)) (Fintype.card (Field p)) = a at h small
  unfold game
  generalize (max _ _ : ℝ) = lhs at h ⊢
  generalize advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal =
    rhs at h ⊢
  exact price hu hq small dup spread h

end
end Frodo.Security.Figure5Matching
