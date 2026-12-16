import SecurityProofs.GHS.PointCoin
import SecurityProofs.GHS.PointMonitor
import SecurityProofs.AppendixC.STSearchTotal
import SecurityProofs.GHSCompat.STSearchTotal
import SecurityProofs.GHSCompat.STBaseINDCache
import SecurityProofs.GHS.PointEventIND
import SecurityProofs.AppendixC.Lemma2Corrected
import SecurityProofs.GHS.PointGame

/-! The two IND-CPA tests detect successful recovery and the first overlap
with a hidden address. Internalizing their auxiliary oracle gives ordinary
testers for the original encryption scheme. -/
namespace Frodo.Security.GHS.Theorem7
open Games OracleComp OracleSpec STChallenge STEventIND
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {PK SK M S R C : Type} {u : ℕ}
  [Fintype PK] [Nonempty PK] [DecidableEq PK] [DecidableEq M] [DecidableEq S] [DecidableEq C]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [SelectableType R]

def winTest (cap : ℕ) (A : (Fin u → PK) → Body u (PK × M) S R C (Fin u × M)) (dummy : M) :=
  SaltPostprocess.reduce cap (liftM (Games.uniform S) : PublicComp (STCoinReplace.H (PK × M) S R) S)
    (STSearchTotal.tester cap A dummy)

private theorem win_game (P : STU.Base PK SK C M R) (u cap : ℕ)
    (A : (Fin u → PK) → Body u (PK × M) S R C (Fin u × M)) (dummy : M) :
    Games.indCPA (freshScheme P S) u cap (STSearchTotal.tester cap A dummy) =
      Games.indCPA (basePKE P) u cap (winTest cap A dummy) := by
  have fresh : freshScheme P S = SaltPostprocess.prepend (basePKE P) (liftM (Games.uniform S)) := by
    unfold freshScheme basePKE SaltPostprocess.prepend
    simp only [Games.PKE.enc, Games.PKE.dec, bind_assoc, pure_bind]
  rw [fresh, SaltPostprocess.indCPA_eq]
  rfl

theorem winTest_total (P : STU.Base PK SK C M R) (hk : probFailure P.keygen = 0) (u cap : ℕ)
    (A : (Fin u → PK) → Body u (PK × M) S R C (Fin u × M)) (dummy : M) :
    probFailure (runROM (Games.indCPA (basePKE P) u cap (winTest cap A dummy))) = 0 := by
  rw [← win_game]
  exact STSearchTotal.tester_total (freshScheme P S) (total_coin _ hk) (fun _ _ =>
    total_bind _ _ (total_coin _ (by simp [Games.uniform])) (fun _ =>
      total_bind _ _ (total_coin _ SelectableType.probFailure_selectElem) (fun _ => total_pure _)))
        u cap A dummy

/-- A final guess is compared only to challenges of the selected user. -/
theorem search_to_ind (P : STU.Base PK SK C M R) (hk : probFailure P.keygen = 0) (u cap : ℕ)
    (A : (Fin u → PK) → Body u (PK × M) S R C (Fin u × M)) (dummy : M) :
    Games.searchAdvantage (runROM (Games.owPCA (freshScheme P S) u cap
      (fun pub => STFigure6.embed (A pub)))) ≤
      Games.indAdvantage (runROM (Games.indCPA (basePKE P) u cap (winTest cap A dummy)))
        (winTest_total P hk u cap A dummy) + (cap:ℝ)/Fintype.card M := by
  have ok := winTest_total P hk u cap A dummy
  rw [← win_game] at ok
  simpa only [Games.indAdvantage_eq, win_game] using
    STSearchTotal.tester_bound (freshScheme P S) u cap A dummy ok

/-- One ordinary IND-CPA tester suffices for the sum of the two
normalized advantages. The GHS convention measures absolute bias. -/
private theorem better_test (P : STU.Base PK SK C M R) (u cap : ℕ)
    (B D : (Fin u → PK) → INDComp (STCoinReplace.H (PK × M) S R) u M C Bool)
    (hb : probFailure (runROM (Games.indCPA (basePKE P) u cap B)) = 0)
    (hd : probFailure (runROM (Games.indCPA (basePKE P) u cap D)) = 0) :
    ∃ b : Bool, let E := if b then STBaseIND.internalize B else STBaseIND.internalize D
    ∃ ok : probFailure (Lemma2.experiment P cap E) = 0,
      indAdvantage (runROM (Games.indCPA (basePKE P) u cap B)) hb +
      indAdvantage (runROM (Games.indCPA (basePKE P) u cap D)) hd ≤
        4 * GHS.advantage (Lemma2.experiment P cap E) ok := by
  have law (L : (Fin u → PK) → INDComp (STCoinReplace.H (PK × M) S R) u M C Bool) :
      runROM (Games.indCPA (basePKE P) u cap L) =
        Lemma2.experiment P cap (STBaseIND.internalize L) :=
    STBaseIND.internalize_auxiliary P u cap L
  rw [← twice_advantage, ← twice_advantage]
  rcases le_total (GHS.advantage _ hb) (GHS.advantage _ hd) with h | h
  · refine ⟨false, (law D) ▸ hd, ?_⟩
    simp only [GHS.advantage, Bool.false_eq_true, ↓reduceIte, ← law D] at h ⊢
    linarith only [h]
  · refine ⟨true, (law B) ▸ hb, ?_⟩
    simp only [GHS.advantage, ↓reduceIte, ← law B] at h ⊢
    linarith only [h]

/-- A fixed choice between the recovery and overlap tests on the same
public computation. Each test internalizes its auxiliary oracle. -/
def publicTest (cap : ℕ) (dummy : M)
    (A : (Fin u → PK) → STEventIND.Body u (PK × M) S R C (Fin u × M))
    (b : Bool) : Lemma2.BaseTest u PK M C :=
  if b then STBaseIND.internalize (winTest cap A dummy)
  else STBaseIND.internalize (eventReduction cap dummy A)

/-- Bound fresh-coin recovery and the first hidden-address overlap together
by one tester against the base PKE and the dummy-address hit probability. -/
theorem public_witness (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (u cap : ℕ) (dummy : M) (A : (Fin u → PK) → STEventIND.Body u (PK × M) S R C (Fin u × M)) :
    ∃ b : Bool, let B := publicTest cap dummy A b
    ∃ ok : probFailure (Lemma2.experiment P cap B) = 0,
      searchAdvantage (runROM (Games.owPCA (freshScheme P S) u cap
        (fun pk => STFigure6.embed (A pk)))) +
      searchAdvantage (runROM (branch P u cap dummy true A)) ≤
      4 * GHS.advantage (Lemma2.experiment P cap B) ok + (cap:ℝ)/Fintype.card M +
        searchAdvantage (runROM (branch P u cap dummy false A)) := by
  have legal := event_legal P total u cap dummy A
  obtain ⟨b, ok, bound⟩ := better_test P u cap (winTest cap A dummy) (eventReduction cap dummy A)
    (winTest_total P total u cap A dummy) legal
  have win := search_to_ind P total u cap A dummy
  have hit := event_to_ind P u cap dummy A legal
  refine ⟨b, ok, (add_le_add win hit).trans ?_⟩
  unfold publicTest
  linarith only [bound]

end
end Frodo.Security.GHS.Theorem7
