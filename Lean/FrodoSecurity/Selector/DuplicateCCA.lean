import Selector.DuplicateKeys
import SecurityProofs.Figure5.WeightIdeal

/-!
Standard FrodoKEM-640 with implicit rejection. Keep the existing CPA
tester and weighted error term. The sharpened key-collision bound
removes the charge for a repeated public matrix seed alone.
-/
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

open private rows from SecurityProofs.Figure5.MatchingCCA
open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private profile_rows profile_cost from SecurityProofs.Figure5.ResidualProfile

private theorem price_tight {x y a b c t : ℝ} {u q : ℕ} (hu : u = 2^32) (hq : q = 2^64)
    (ha : a < 7/2^65 + 1/2^127)
    (hb : b ≤ (u.choose 2 : ℝ) * (1/2^256 + 1/2^10240))
    (ht : t ≤ 1/2^256 + 1/2^9600) (h : x ≤ y + a + b + c + (q : ℝ)*t) :
    x < y + (7/2^65 + 1/2^126) + c := by
  have tiny (n : ℕ) (hn : 256 ≤ n) : (1:ℝ)/2^n ≤ 1/2^256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have ht' := ht.trans (add_le_add (le_refl _) (tiny 9600 (by decide)))
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (tiny 10240 (by decide))) (by positivity))
  rw [hu, Nat.choose_two_right] at hb'
  rw [hq] at h
  norm_num at ha hb' h ht' ⊢
  linarith only [ha,hb',h,ht']

/-- A single named CPA test with the 7/2^65 overhead. The proof
needs no assumption about the distribution of the public matrix seeds. -/
theorem cca_ideal640_weighted_tight (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u)
    (b : Finset Bits) (cover : ∀ x, rows (pke p (model p family x)) (wire p) u cap (A x) ⊆ b)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hf : ∀ x pp, Within publicF (A x pp) q)
    (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : game (setupLaw p) p (model p family) u cap A none = 0) :
    let B := profileTest p u cap family A b
    ∃ (legal : sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B none = 0),
    max (mean (setupLaw p) (fun x => residual (pke p (model p family x)) (wire p) u cap (A x)))
        (advantage (game (setupLaw p) p (model p family) u cap A) ok) <
      advantage (sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u cap B) legal +
      (7/2^65 + 1/2^126) + mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p) u cap (A x) b) := by
  intro B
  obtain ⟨legal,h⟩ := cca_shared_weighted (setupLaw p) (fun x => pke p (model p family x)) (wire p)
    (fun x => Figure5Profile.key_total p _) (Vector.replicate p.secBytes 0 : Field p) rfl
    (profile_binding p) (profile_rows p) (fun e => Figure5G2Collision.profile_pair_eq p e)
    (Figure5PriorInputs.profile_binds p) u cap q q q A b cover hg hf hd ok
  have spread := overallSpread_le p family u
  have seed : 8*p.seedSEBytes = 256 := by
    simp [Profile.seedSEBytes, Profile.secBytes, Profile.b, level, variant]
  have exc : exceptionBits p = 9600 := by simp [exceptionBits,level,variant]
  rw [seedMass, seed, exc] at spread
  refine ⟨legal,?_⟩
  have dup := mean_duplicate_tight p family u
  have gamma : Spreadness.gamma (SamplerLaw.level p) = 10240 := by
    rw [← gamma_split p, seed, exc]
  rw [seedMass, seed, gamma] at dup
  have small := profile_cost p level variant u cap q hu hc hq
  generalize mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) = cost at dup h
  generalize mean (setupLaw p) (fun x => meanSpread (pke p (model p family x)) u) = t at spread h
  generalize mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p) u cap (A x) b) = r at h ⊢
  generalize overhead u (u*cap) q q q (Fintype.card (Field p)) (Fintype.card (Salt p))
      (Fintype.card (Field p)) (Fintype.card (Field p)) = a at h small
  unfold game
  generalize (max _ _ : ℝ) = lhs at h ⊢
  exact price_tight hu hq small dup spread h

end
end Frodo.Security.Figure5Matching
