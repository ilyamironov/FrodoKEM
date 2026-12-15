import Selector.ClassicalCCA

/-! # Implicit rejection in a family indexed by a random table

Averaging the per-table absolute win biases keeps the average absolute
PKE bias on the right. A bound on the average selector score suffices.
-/
namespace Frodo.Security.GHS.Theorem8
open Games OracleComp USimulation UChallenge
open DeferredSampling (mean mean_le mean_add_pointwise mean_const)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {PK SK C M S R K X : Type} {u : ℕ} [NeZero u]
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]
  [SelectableType K] [SelectableType R]
  [∀ j, SelectableType ((STU.Oracles (PK × M) S C R K).range j)]
  [Fintype X] [Nonempty X]

private theorem scale_left (c : ℝ) (f : X → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  rw [mean, mean, ← Finset.mul_sum, mul_div_assoc]

theorem direct_average (P : X → STU.Base PK SK C M R)
    (total : ∀ x, probFailure (P x).keygen = 0)
    (cap q qH qD t : ℕ) (hq : 0 < q) (dummy : M) (A : X → Attack u PK M S C R K)
    (queries : ∀ x p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A x p) q)
    (hf : ∀ x p, Within UQueryExtraction.fCost (A x p) qH)
    (hd : ∀ x p, Within UQueryExtraction.dCost (A x p) qD)
    (ok : ∀ x, probFailure (runROM (indCCA (kem (P x)) u cap (A x))) = 0)
    (D : ℝ) (bound : mean (fun x => selectedError (P x) cap q dummy (A x)) ≤ D) :
    ∃ (B : X → Lemma2.BaseTest u PK M C)
      (legal : ∀ x, probFailure (Lemma2.experiment (P x) cap (B x)) = 0),
      2 * mean (fun x => advantage (runROM (indCCA (kem (P x)) u cap (A x))) (ok x)) ≤
        2 * mean (fun x => advantage (Lemma2.experiment (P x) cap (B x)) (legal x)) +
        Theorem7.saltCost u cap q t (Fintype.card M) (Fintype.card S) +
        (q:ℝ) * D + mean (fun x => keyCollision (P x) u) +
        (qH:ℝ)/Fintype.card M + replay u cap qD (Fintype.card M) (Fintype.card S) := by
  choose B legal h using fun x => direct_selected (P x) (total x) cap q qH qD t hq dummy
    (A x) (queries x) (hf x) (hd x) (ok x)
  have avg := mean_le _ _ h
  simp only [mean_add_pointwise, mean_const, scale_left] at avg
  refine ⟨B, legal, avg.trans ?_⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg q))) le_rfl) le_rfl) le_rfl

end
end Frodo.Security.GHS.Theorem8
