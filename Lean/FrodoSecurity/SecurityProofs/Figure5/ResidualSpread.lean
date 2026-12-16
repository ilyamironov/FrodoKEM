import SecurityProofs.Figure5.ResidualProfile
import SecurityProofs.Figure5.IdealExpansionCCA

/-! Average the largest single ciphertext mass over the shared expansion
table. The good-table event holds simultaneously for all public keys and
messages, including keys generated with that same table. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean mean_mono mean_add const_mean)
open UCCAAverage (expect expect_const)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical ENNReal
noncomputable section

attribute [local instance] keyFintype secretFintype finiteBody

/-- The tagged noise expansion table leaves the matrix-seed hash unchanged. -/
theorem seedCollision_primitives (p : Profile) (base : Primitives) (T : Table p) :
    seedCollision p (primitives p base T) = seedCollision p base := by
  have eq : (Frodo.AlgebraicIetf.ops p (primitives p base T)).matrixSeed =
      (Frodo.AlgebraicIetf.ops p base).matrixSeed := funext (master_seed p base T)
  exact congrArg (fun g : Frodo.Ietf.Bytes 16 → Frodo.Ietf.Bytes 16 =>
    DeferredSampling.mean fun z => DeferredSampling.mean fun y => if g z = g y then (1:ℝ) else 0) eq

private theorem meanSpread_of_atom {PK SK C M R : Type}
    [Fintype PK] [Fintype SK] [Fintype C] [DecidableEq C] [Fintype M] [Fintype R]
    (P : ExplicitPKE PK SK C M R) (total : probFailure P.keygen = 0) (u : ℕ)
    (b : ℝ) (hb : 0 ≤ b) (mass : ∀ pk m c, Figure5CipherAtom.atom P pk m c ≤ b) :
    meanSpread P u ≤ b := by
  apply le_trans _ (expect_const (STEventTrace.keys P.keygen u) (UTwoKeys.keys_total P.keygen total u) b).le
  apply Finset.sum_le_sum
  intro ps _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply spreadRate_le _ _ hb
  intro i m c
  simpa only [Figure5CipherAtom.atom, Figure5CipherAtom.eqScore, eq_comm] using mass (ps i).1 m c

open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private Figure5Expansion.indicator_mean Figure5Expansion.triv_atom
  from SecurityProofs.Figure5.IdealExpansionCCA

/-- On a good table each ciphertext has at most one encryption seed.
The exceptional-table probability is independent of the number of users. -/
theorem meanSpread_ideal (p : Profile) (base : Primitives) (u : ℕ) :
    mean (tableLaw p) (fun T => meanSpread (pke p (primitives p base T)) u) ≤
      seedMass p + 1 / (2 : ℝ)^exceptionBits p := by
  let bad := Figure5ExpansionAtom.Bad p base
  have charge : mean (tableLaw p) (fun T => if bad T then 1 else 0) ≤
      1 / (2 : ℝ)^exceptionBits p := by
    rw [Figure5Expansion.indicator_mean]
    exact (Figure5ExpansionAtom.bad_bound p base).trans_eq (exception_compact p)
  have pos : 0 ≤ seedMass p := by unfold seedMass; positivity
  apply le_trans _ (add_le_add (const_mean (tableLaw p) (seedMass p)).le charge)
  rw [← mean_add]
  apply mean_mono
  intro T _
  have total := Figure5Profile.key_total p (primitives p base T)
  by_cases h : bad T
  · rw [ite_eq_left h]
    exact (meanSpread_of_atom _ total u 1 zero_le_one
      (Figure5Expansion.triv_atom p (primitives p base T))).trans (le_add_of_nonneg_left pos)
  · rw [ite_eq_right h, add_zero]
    exact meanSpread_of_atom _ total u _ pos (Figure5ExpansionAtom.good_atom p base T h)

end
end Frodo.Security.Figure5Matching
