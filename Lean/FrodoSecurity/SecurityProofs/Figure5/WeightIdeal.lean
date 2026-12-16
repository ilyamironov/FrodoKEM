import SecurityProofs.Figure5.WeightCCA
import SecurityProofs.Figure5.ResidualIdeal

/-! The numerical Figure 5 bound for standard FrodoKEM-640 with
a setup-independent oracle tape and selected per-user failure rates. -/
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
open private price from SecurityProofs.Figure5.ResidualIdeal
open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private profile_rows profile_cost from SecurityProofs.Figure5.ResidualProfile

private theorem covered_union {T : Type} [Fintype T] (f : T → Finset Bits) (x : T) :
    f x ⊆ Finset.univ.biUnion f :=
  fun _ ha => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,ha⟩

/-- One finite oracle cover chosen before the sampling of either shared
primitive. Its size is only used to give an exact finite probability law. -/
def unionRows (p : Profile) (u cap : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) : Finset Bits :=
  Finset.univ.biUnion fun x => rows (pke p (model p family x)) (wire p) u cap (A x)

theorem unionRows_cover (p : Profile) (u cap : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (x : Setup p) :
    rows (pke p (model p family x)) (wire p) u cap (A x) ⊆ unionRows p u cap family A :=
  covered_union (fun y => rows (pke p (model p family y)) (wire p) u cap (A y)) x

/-- One fixed public reduction for all the selected-error bounds.
Only its analysis changes between the statistical and DLWE proofs. -/
def profileTest (p : Profile) (u cap : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (b : Finset Bits) (x : Setup p) :=
  eventTestAt (pke p (model p family x)) (wire p) (Vector.replicate p.secBytes 0 : Field p)
    u cap (A x) b

/-- The canonical test uses a tape covering the entire public setup law. -/
def selectorTest (p : Profile) (u cap : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) :=
  profileTest p u cap family A (unionRows p u cap family A)

/-- Probability reduction for implicit rejection with the literal Figure 5
hash inputs. Both sides use the same setup and the same challenge caps. -/
theorem cca_ideal640_weighted (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (family : SeedMap → Primitives)
    (table : ∀ g z, (Frodo.AlgebraicIetf.ops p (family g)).matrixSeed z = g z)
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
      (9/2^65 + 1/2^126) + mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p) u cap (A x) b) := by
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
  have dup : mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) ≤
      (u.choose 2 : ℝ) * (2/2^128) := mean_seed_cost p family table u
  have small := profile_cost p level variant u cap q hu hc hq
  generalize mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) = cost at dup h
  generalize mean (setupLaw p) (fun x => meanSpread (pke p (model p family x)) u) = t at spread h
  generalize mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p) u cap (A x) b) = r at h ⊢
  generalize overhead u (u*cap) q q q (Fintype.card (Field p)) (Fintype.card (Salt p))
      (Fintype.card (Field p)) (Fintype.card (Field p)) = a at h small
  unfold game
  generalize (max _ _ : ℝ) = lhs at h ⊢
  exact price hu hq small dup spread h

end
end Frodo.Security.Figure5Matching
