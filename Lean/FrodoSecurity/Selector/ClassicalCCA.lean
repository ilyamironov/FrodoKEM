import Selector.ClassicalDirect
import Selector.ClassicalWatch
import Selector.ClassicalWeights

/-!
# Implicit rejection with a public selector

The sole encryption test reports the first address overlap. This removes
the final plaintext-guessing test. Identical public keys are screened
and their full probability is charged in the doubled-bias convention.
-/
namespace Frodo.Security.GHS.Theorem8
open Games OracleComp USimulation UChallenge UCCAAverage
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {PK SK C M S R K : Type} {u : ℕ} [NeZero u]
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]
  [SelectableType K] [SelectableType R]
  [∀ j, SelectableType ((STU.Oracles (PK × M) S C R K).range j)]


/-- The public selector reports the owner of a uniformly chosen query slot
when that slot first exposes a public address. It can abstain. -/
def selectedError (P : STU.Base PK SK C M R) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K) : ℝ :=
  expect (STEventTrace.keys P.keygen u) fun ks =>
    ∑ i, selector P.enc cap q dummy A (Extract.pub ks) i * GHS5.singleWorst P (ks i)

/-- Generic reduction. No bound on, or simulation hypothesis about,
the selected error is an input to this theorem. -/
theorem direct_selected (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap q qH qD t : ℕ) (hq : 0 < q) (dummy : M) (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (hf : ∀ p, Within UQueryExtraction.fCost (A p) qH)
    (hd : ∀ p, Within UQueryExtraction.dCost (A p) qD)
    (ok : probFailure (runROM (indCCA (kem P) u cap A)) = 0) :
    ∃ (B : Lemma2.BaseTest u PK M C) (legal : probFailure (Lemma2.experiment P cap B) = 0),
      2 * advantage (runROM (indCCA (kem P) u cap A)) ok ≤
        2 * advantage (Lemma2.experiment P cap B) legal +
        Theorem7.saltCost u cap q t (Fintype.card M) (Fintype.card S) +
        (q:ℝ) * selectedError P cap q dummy A +
        keyCollision P u + (qH:ℝ)/Fintype.card M +
        replay u cap qD (Fintype.card M) (Fintype.card S) := by
  let fee := fun ks : Fin u → PK × SK =>
    Theorem7.Selected.charge P ks (counts P.enc cap dummy A (Extract.pub ks))
  obtain ⟨B, legal, bound⟩ := direct_with_fee P total cap q qH qD t dummy A queries hf hd ok fee
    (weighted_ne_top P cap q dummy A queries) (fun ks inj => by
      have eq : counts P.enc cap dummy A (Extract.pub ks) =
          Theorem7.Selected.visits P.enc (Extract.pub ks)
            (Extract.solver cap dummy A (Extract.pub ks)) (Hist.empty (limit:=cap)) ∅ ∅ := by
        funext i
        exact ite_eq_left inj
      unfold fee
      rw [eq]
      exact Theorem7.Selected.watch_selected P ks dummy _ cap inj)
  refine ⟨B, legal, ?_⟩
  have same (ks : Fin u → PK × SK) :
      (if Function.Injective (Extract.pub ks) then (fee ks).toReal else 0) =
      (q:ℝ) * ∑ i, selector P.enc cap q dummy A (Extract.pub ks) i * GHS5.singleWorst P (ks i) := by
    by_cases inj : Function.Injective (Extract.pub ks)
    · rw [ite_eq_left inj]
      exact weighted_eq P cap q dummy A queries hq ks
    · simp [inj, selector, counts]
  have factor : expect (STEventTrace.keys P.keygen u) (fun ks =>
      if Function.Injective (Extract.pub ks) then (fee ks).toReal else 0) =
      (q:ℝ) * selectedError P cap q dummy A := by
    simp only [same, selectedError, expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [factor] at bound
  exact bound

end
end Frodo.Security.GHS.Theorem8
