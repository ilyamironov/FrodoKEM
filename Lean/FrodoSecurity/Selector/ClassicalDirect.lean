import SecurityProofs.GHS.BoundedComposition

/-!
# Classical CCA security with a public-query correctness charge

The first overlap with a challenge is handled by the usual public monitor.
A separate nonnegative charge on distinct lists pays for the simulation
of plaintext checks. Screening duplicate public keys makes the charge
independent of the secret-key matching argument in the paired reduction.
-/
namespace Frodo.Security.GHS.Theorem8
open Games OracleComp USimulation UChallenge UCCAAverage
open private Theorem7.dummy_bound from SecurityProofs.GHS.PointBound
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

/-- On distinct public keys, extract the first public overlap from the CCA
attack. The collision term covers the fixed response on duplicate keys. -/
def selectorSolver (cap : ℕ) (dummy : M) (A : Attack u PK M S C R K) :
    Theorem7.Attack u PK M S C R := fun pk =>
  if Function.Injective pk then Extract.solver cap dummy A pk else pure (0,dummy)

/-- The single IND-CPA tester for the selector reductions. The false branch
of Theorem 7 reports overlap and never needs a secret key from the game. -/
def selectorTest (P : STU.Base PK SK C M R) (cap : ℕ) (dummy : M)
    (A : Attack u PK M S C R K) : Lemma2.BaseTest u PK M C :=
  Theorem7.test cap dummy P (selectorSolver cap dummy A) false

theorem selectorTest_legal (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap : ℕ) (dummy : M) (A : Attack u PK M S C R K) :
    probFailure (Lemma2.experiment P cap (selectorTest P cap dummy A)) = 0 := by
  let D := Theorem7.compile P (selectorSolver cap dummy A)
  let E := Theorem7.eventReduction cap dummy D
  change probFailure (runROM (indCPA (STBaseIND.plain P) u cap (STBaseIND.internalize E))) = 0
  rw [← STBaseIND.internalize_auxiliary P u cap E]
  exact Theorem7.event_legal P total u cap dummy D

/-- A direct reduction with the expected charge on injective public-key
lists, plus the probability of a repeated public key in doubled bias. -/
theorem direct_with_fee (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap q qH qD t : ℕ) (dummy : M) (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (hf : ∀ p, Within UQueryExtraction.fCost (A p) qH)
    (hd : ∀ p, Within UQueryExtraction.dCost (A p) qD)
    (ok : probFailure (runROM (indCCA (kem P) u cap A)) = 0)
    (fee : (Fin u → PK × SK) → ℝ≥0∞) (finite : ∀ ks, fee ks ≠ ⊤)
    (hop : ∀ ks, Function.Injective (Extract.pub ks) →
      let a := Extract.solver cap dummy A (Extract.pub ks)
      probOutput (close ∅ (Theorem7.watch P ks a (Hist.empty (limit:=cap)) ∅ ∅)) true ≤
        probOutput (close ∅ (Theorem7.online P (Extract.pub ks) dummy true
          (Theorem7.compileAt P (Extract.pub ks) a) (Hist.empty (limit:=cap)) ∅ ∅)) true +
        fee ks) :
    let B := selectorTest P cap dummy A
    let legal := selectorTest_legal P total cap dummy A
    2 * advantage (runROM (indCCA (kem P) u cap A)) ok ≤
        2 * advantage (Lemma2.experiment P cap B) legal +
        Theorem7.saltCost u cap q t (Fintype.card M) (Fintype.card S) +
        expect (STEventTrace.keys P.keygen u) (fun ks =>
          if Function.Injective (Extract.pub ks) then (fee ks).toReal else 0) +
        keyCollision P u + (qH:ℝ)/Fintype.card M +
        replay u cap qD (Fintype.card M) (Fintype.card S) := by
  let D := selectorSolver cap dummy A
  have budget (p) : Within Theorem7.jointCost (D p) q := by
    unfold D selectorSolver
    split
    · apply Extract.budget _ _ _ _ (fun _ => rfl) rfl
      rw [Theorem7.jointCost, Extract.charge_joint]
      exact queries p
    · trivial
  have single : Theorem7.SingleOnDuplicates D := by
    intro pk dup
    rw [show D pk = pure (0,dummy) from ite_eq_right dup]
    exact ⟨trivial,trivial,trivial⟩
  let E := Theorem7.eventReduction cap dummy (Theorem7.compile P D)
  have legal := Theorem7.event_legal P total u cap dummy (Theorem7.compile P D)
  have law : runROM (Games.indCPA (Theorem7.basePKE P) u cap E) =
      Lemma2.experiment P cap (selectorTest P cap dummy A) :=
    STBaseIND.internalize_auxiliary P u cap E
  have test := Theorem7.event_to_ind P u cap dummy (Theorem7.compile P D) legal
  rw [← twice_advantage] at test
  have h := test.trans (add_le_add le_rfl (Theorem7.dummy_bound P cap q t dummy D budget single))
  simp only [advantage, ← law]
  refine (cca_touch P total cap qH qD A hf hd ok).trans
    (add_le_add_left (add_le_add_left (le_trans ?_ (add_le_add (add_le_add h le_rfl) le_rfl)) _) _)
  rw [keyCollision, ← Extract.expect_collision]
  unfold Theorem7.branch
  change _ ≤ searchAdvantage (runROM (drawKeys (H:=Theorem7.Points PK M S R)
      (liftM P.keygen) u >>= _)) + _ + _
  simp only [Theorem7.key_average P, ← Extract.expect_add]
  apply UCandidateAverage.expect_le
  intro ks
  by_cases inj : Function.Injective (Extract.pub ks)
  · rw [ite_eq_left inj, ite_eq_left inj, ite_eq_left inj, add_zero]
    have realBound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨probOutput_ne_top, finite ks⟩) (hop ks inj)
    rw [ENNReal.toReal_add probOutput_ne_top (finite ks)] at realBound
    have eq : D (Extract.pub ks) = Extract.solver cap dummy A (Extract.pub ks) :=
      ite_eq_left inj
    change _ ≤ Theorem7.hit P cap ks dummy true (D (Extract.pub ks)) + _
    rw [eq]
    exact (Extract.touchScore_le_watch P cap dummy A ks).trans realBound
  · rw [ite_eq_right inj, ite_eq_right inj, ite_eq_right inj]
    exact le_add_of_nonneg_left (add_nonneg
      ENNReal.toReal_nonneg le_rfl)

end
end Frodo.Security.GHS.Theorem8
