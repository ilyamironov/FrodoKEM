import BadDigest
import SecurityProofs.Figure5.IdealExpansionCCA

/-! A single exceptional tagged expansion table covers every user and
every public-key digest, including collisions in the digest list. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open private Figure5Expansion.indicator_mean from SecurityProofs.Figure5.IdealExpansionCCA
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 250000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite

def good {p : Profile} {u : ℕ} [NeZero u] (base : Ietf.Primitives) (c : ℕ) (ε : ℝ) (θ : Setup p u) :=
  Function.Injective (digest (cfg base c θ)) ∧
    ∀ i, GHS5.Spread (registered (primitives p base θ.2.1) (cfg base c θ)) (digest (cfg base c θ) i) ε

private theorem spread_injective {PK SK C M R : Type} [Fintype R]
    (P : STU.Base PK SK C M R) (pk : PK)
    (inj : ∀ m, Function.Injective (P.enc pk m)) :
    GHS5.Spread P pk (1 / (Fintype.card R : ℝ)) := by
  intro m ct
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_le_one, Finset.card_le_one]
  intro r hr t ht
  exact inj m ((Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp ht).2.symm)

variable (p : Profile) (base : Ietf.Primitives) (u c : ℕ) [NeZero u]

/-- Even an unregistered address resolves to some public key. The one
good-table event covers the key selected by this lookup. -/
theorem registered_spread (T : Figure5Expansion.Table p) (ok : ¬ Figure5ExpansionAtom.Bad p base T)
    (a : Config p u c) (d : Field p) :
    GHS5.Spread (registered (primitives p base T) a) d (1 / (Fintype.card (Seed p) : ℝ)) := by
  apply spread_injective
  intro m
  exact Figure5ExpansionAtom.good_injective p base T ok
    (a.keys (Function.invFun (digest a) d)).1 m

variable [Fintype (Setup p u)]

theorem badSpread_le :
    (mean (law p u) fun θ => if (∀ i, GHS5.Spread
      (registered (primitives p base θ.2.1) (cfg base c θ)) (digest (cfg base c θ) i)
      (1 / (Fintype.card (Seed p) : ℝ))) then (0:ℝ) else 1) ≤
      1 / (2:ℝ)^exceptionBits p := by
  let B := Figure5ExpansionAtom.Bad p base
  have bad : (mean (tableLaw p) fun T => if B T then (1:ℝ) else 0) ≤ 1 / (2:ℝ)^exceptionBits p := by
    rw [Figure5Expansion.indicator_mean]
    exact (Figure5ExpansionAtom.bad_bound p base).trans_eq (exception_compact p)
  rw [mean_law]
  apply le_trans _ (const_mean (flat (Fin u → KeyCoins p)) _).le
  apply mean_mono
  intro coins _
  apply le_trans _ bad
  apply mean_mono
  intro T _
  apply le_trans _ (const_mean (flat (G₁ p)) _).le
  apply mean_mono
  intro g _
  by_cases h : B T
  · rw [ite_eq_left h]
    split <;> norm_num
  · rw [ite_eq_right h]
    apply le_of_eq
    exact ite_eq_left (fun i => registered_spread p base u c T h _ _)

private theorem reject_union (A B : Prop) [Decidable A] [Decidable B] [Decidable (A ∧ B)] :
    (if A ∧ B then (0:ℝ) else 1) ≤ (if A then 0 else 1) + (if B then 0 else 1) := by
  by_cases a : A <;> by_cases b : B <;> simp [a,b]

theorem badSetup_le :
    (mean (law p u) fun θ => if good base c (1 / (Fintype.card (Seed p) : ℝ)) θ then (0:ℝ) else 1) ≤
      duplicateKeyMass p base u + (u.choose 2 : ℝ) / Fintype.card (Field p) +
        1 / (2:ℝ)^exceptionBits p := by
  apply le_trans _ (add_le_add (badDigest_le p base u c) (badSpread_le p base u c))
  rw [←mean_add]
  apply mean_mono
  intro θ _
  unfold good
  exact @reject_union _ _ _ _ (Classical.propDecidable _)

theorem badSetup_32 (hu : u = 2^32) :
    (mean (law p u) fun θ => if good base c (1 / (Fintype.card (Seed p) : ℝ)) θ then (0:ℝ) else 1) <
      2^63 / 2^(8*p.seedSEBytes) + (u.choose 2 : ℝ) / Fintype.card (Field p) +
        1 / (2:ℝ)^exceptionBits p :=
  (badSetup_le p base u c).trans_lt
    (add_lt_add_left (add_lt_add_left (duplicateKeyMass_32_lt p base u hu) _) _)

end
end Frodo.Security.SeedOnly.Wire
