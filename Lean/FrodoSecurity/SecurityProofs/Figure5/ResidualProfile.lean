import SecurityProofs.Figure5.MatchingProfile
import SecurityProofs.Figure5.ResidualCCA
import SecurityProofs.Figure5.ResidualDuplicate

/-! Specialize the classical multi-target reduction to the Figure 5 byte
layout. The ordinary CPA game keeps the original user and challenge caps. -/
namespace Frodo.Security.Figure5Matching
open Games OracleSpec OracleComp Figure5Profile
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open STChallenge (INDComp)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

attribute [local instance] bytesSampler

local instance keyFintype (p : Profile) : Fintype (Pub p) := finitePub p
local instance secretFintype (p : Profile) : Fintype (Frodo.Algebraic.Mat p.d p.n 8) := finiteSK p
local instance bodyExists (p : Profile) : Nonempty (Body p) :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0⟩⟩

local instance finiteBody (p : Profile) : Fintype (Body p) :=
  Fintype.ofEquiv ((Fin 8 → Fin p.n → Fin (2^p.d)) × (Fin 8 → Fin 8 → Fin (2^p.d)))
    ⟨fun v => ⟨v.1,v.2⟩,fun c => (c.B',c.C),fun _ => rfl,fun _ => rfl⟩

private theorem profile_rows (p : Profile) :
    ∀ d m s e n t, (wire p).digest d ++ (wire p).msg m ++ (wire p).salt s =
      (wire p).digest e ++ (wire p).msg n ++ (wire p).salt t → d=e ∧ m=n ∧ s=t := by
  intro d m s e n t h
  simpa only [Prod.mk.injEq] using Figure5Wire.derivation_address_inj p
    (a₁ := (d,m,s)) (a₂ := (e,n,t)) h

private theorem profile_cost (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (u cap q : ℕ)
    (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64) :
    overhead u (u*cap) q q q (Fintype.card (Field p)) (Fintype.card (Salt p))
      (Fintype.card (Field p)) (Fintype.card (Field p)) < 7/2^65 + 1/2^127 := by
  have salts : Fintype.card (Salt p) = 2^(8*p.saltBytes) := by
    rw [← Fintype.card_congr (SeededEncryption.bytesEquiv p.saltBytes), Fintype.card_fun, Fintype.card_fin]
    simp only [Fintype.card_fin, pow_mul]
    rfl
  have sec : 8*p.secBytes = 128 := by simp [Profile.secBytes, Profile.b, level]
  have salt : 8*p.saltBytes = 256 := by simp [Profile.saltBytes, Profile.secBytes, Profile.b, level, variant]
  rw [hu, hc, hq, keyspace, salts, sec, salt]
  exact overhead640

private theorem combine_costs {x y a b c d e f : ℝ}
    (h₁ : a < e) (h₂ : b ≤ f) (h : x ≤ y + a + b + c + d) :
    x < y + e + f + c + d :=
  h.trans_lt (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl h₁) h₂) le_rfl) le_rfl)

open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic in
/-- Standard Frodo-640, either matrix generator. The numerical terms cover
the overlap and digest charges. The probability of equal public matrix seeds
and the key-dependent failure and spread terms remain explicit. -/
theorem cca_to_cpa640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (pr : Primitives) (A : Attacker p u)
    (hg : ∀ pp, Within publicG₂ (A pp) q) (hf : ∀ pp, Within publicF (A pp) q)
    (hd : ∀ pp, Within decapsCost (A pp) q)
    (ok : probFailure (runROM (indCCA (saltedFO (pke p pr) (wire p)) u cap A)) = 0) :
    let B := eventTest (pke p pr) (wire p) (Vector.replicate p.secBytes 0 : Field p) u cap A
    ∃ (legal : probFailure (runROM (Games.indCPA (Figure5ResidualCPA.base (pke p pr)) u cap B)) = 0),
      indAdvantage (runROM (indCCA (saltedFO (pke p pr) (wire p)) u cap A)) ok <
        indAdvantage (runROM (Games.indCPA (Figure5ResidualCPA.base (pke p pr)) u cap B)) legal +
        (7/2^65 + 1/2^127) + (u.choose 2 : ℝ) * seedCollision p pr +
        (q : ℝ) * meanFailure (pke p pr) u + (q : ℝ) * meanSpread (pke p pr) u := by
  intro B
  let dummy : Field p := Vector.replicate p.secBytes 0
  obtain ⟨legal, bound⟩ := cca_to_cpa (pke p pr) (wire p) (Figure5Profile.key_total p pr) dummy
    rfl (profile_binding p) (profile_rows p) (fun e => Figure5G2Collision.profile_pair_eq p e)
    (Figure5PriorInputs.profile_binds p) u cap q q q A hg hf hd ok
  have dup : duplicate (pke p pr) (wire p) u ≤ (u.choose 2 : ℝ) * seedCollision p pr := by
    have eq (f : Fin u → Bits) :
        collision f = if Function.Injective f then (0 : ℝ) else 1 := by
      unfold collision
      by_cases h : Function.Injective f <;> simp only [h,ite_true,ite_false]
    simp only [duplicate,eq]
    exact duplicate_bound p pr u
  refine ⟨legal,?_⟩
  have small := profile_cost p level variant u cap q hu hc hq
  generalize duplicate (pke p pr) (wire p) u = b at bound dup
  generalize seedCollision p pr = rate at dup ⊢
  exact combine_costs small dup bound

end
end Frodo.Security.Figure5Matching
