import SecurityProofs.Figure5.ResidualProfile
import SecurityProofs.Figure5.IdealExpansionCCA

/-! Average the maximum decryption error for the user list. Message
independence allows one fixed test per key. Summing these tests costs a
factor of the number of users, regardless of the number of challenges. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp DeferredSampling UCCAAverage
open scoped Classical ENNReal
noncomputable section

private theorem failure_sum {PK SK C M R : Type}
    [Fintype PK] [Fintype SK] [Fintype M] [Fintype R] [Nonempty R] [DecidableEq M]
    (P : ExplicitPKE PK SK C M R) (ok : probFailure P.keygen = 0)
    (m₀ : M) (u : ℕ)
    (same : ∀ pk sk r m, P.decrypt sk (P.encrypt pk m r) = m ↔
      P.decrypt sk (P.encrypt pk m₀ r) = m₀) :
    meanFailure P u ≤ (u : ℝ) * (probOutput (do
      let k ← P.keygen
      let r ← Games.uniform R
      return decide (P.decrypt k.2 (P.encrypt k.1 m₀ r) ≠ m₀)) true).toReal := by
  let test (k : PK × SK) : ProbComp Bool := do
    let r ← Games.uniform R
    return decide (P.decrypt k.2 (P.encrypt k.1 m₀ r) ≠ m₀)
  let cost (k : PK × SK) := (probOutput (test k) true).toReal
  let draw := STEventTrace.keys P.keygen u
  have marginal (i : Fin u) :
      expect draw (fun ps => cost (ps i)) = (probOutput (P.keygen >>= test) true).toReal := by
    rw [← UTwoKeys.single_law P.keygen ok i test true, bind_mass]
  refine le_trans (b := expect draw (fun ps => ∑ i, cost (ps i))) ?_ ?_
  · apply exp_mono
    intro ps _
    have nn (j : Fin u) : 0 ≤ cost (ps j) := ENNReal.toReal_nonneg
    -- Match the internal equality decision used by meanFailure.
    let _ : DecidableEq M := fun _ _ => Classical.propDecidable _
    apply failureRate_le _ _ (Finset.sum_nonneg fun j _ => nn j)
    intro i m
    apply le_trans _ (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i))
    unfold cost test
    rw [uniform_mass]
    apply mean_le
    intro r
    have h := same (ps i).1 (ps i).2 r m
    by_cases good : P.decrypt (ps i).2 (P.encrypt (ps i).1 m r) = m
    · simp [good,h.mp good]
    · simp [good,mt h.mpr good]
  · conv_lhs => unfold expect; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    change ∑ i, expect draw (fun ps => cost (ps i)) ≤ (u : ℝ) * (probOutput (P.keygen >>= test) true).toReal
    simp only [marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

open Frodo Ietf Figure5Profile
open Frodo.KEM (Profile)
attribute [local instance] bytesSampler keyFintype secretFintype

/-- The single-user term is measured for the same fixed primitive functions
as the multi-user game. No independence across user failure events is needed. -/
theorem meanFailure_bound (p : Profile) (pr : Primitives) (u : ℕ) :
    meanFailure (pke p pr) u ≤ (u : ℝ) * seededFailure p pr := by
  rw [seededFailure_eq_zeroFailureGame]
  exact failure_sum (pke p pr) (real_keys p pr) (zeroMessage p) u
    (fun pk sk r m => seeded_success_iff p pr pk sk r m (zeroMessage p))

open Figure5Expansion

/-- A single ideal expansion table serves every user and every challenge.
Average the fixed-table bound only after taking the maximum over users. -/
theorem meanFailure_ideal (p : Profile) (base : Primitives) (u : ℕ) :
    Figure5MixtureSecurity.mean (tableLaw p)
      (fun T => meanFailure (pke p (primitives p base T)) u) ≤ (u : ℝ) * table4 p := by
  apply (Figure5MixtureSecurity.mean_mono (tableLaw p) (fun T _ =>
    meanFailure_bound p (primitives p base T) u)).trans
  rw [Figure5MixtureSecurity.mean_scale]
  exact mul_le_mul_of_nonneg_left (mean_seededFailure_lt p base).le (Nat.cast_nonneg _)

end
end Frodo.Security.Figure5Matching
