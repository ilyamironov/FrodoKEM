import Selector.ExplicitVisits
import Selector.ClassicalCCA
import Selector.ClassicalFresh

/-!
# Public selection in the explicit-rejection simulation

Sample a public G query slot uniformly from the budget. If it addresses
a user, charge that user's worst-message failure rate. Unused slots and
queries at other keys contribute zero. Repeated public keys are charged
separately, so the selector abstains on those lists.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp USimulation DeferredSampling UCCAAverage
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

section
variable {PK SK C M S R K : Type} {u : ℕ} [NeZero u]
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]

private def expectedVisits (enc : PK → M → R → C) (cap : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) : ℝ :=
  mean fun b : Bool => mean fun f : (PK × M) × C × S → K => mean fun G : PK × M × S → R =>
    visits enc pk b (fun pm s => G (pm.1,pm.2,s)) (fun pm ct => f (pm,ct))
      (A pk) [] (Hist.empty (limit:=cap)) i

private theorem expected_nonneg (enc : PK → M → R → C) (cap : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) :
    0 ≤ expectedVisits enc cap A pk i := by
  unfold expectedVisits mean
  apply div_nonneg _ (by positivity)
  refine Finset.sum_nonneg fun b _ => div_nonneg ?_ (by positivity)
  refine Finset.sum_nonneg fun f _ => div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun G _ => visits_nonneg _ _ _ _ _ _ _ _ _

private theorem expected_le (enc : PK → M → R → C) (cap qG : ℕ)
    (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ p, Within UQueryExtraction.gCost (A p) qG) (pk : Fin u → PK)
    (inj : Function.Injective pk) : ∑ i, expectedVisits enc cap A pk i ≤ (qG : ℝ) := by
  have h (b : Bool) (f : (PK × M) × C × S → K) (G : PK × M × S → R) :=
    sum_visits_le enc pk b (fun pm s => G (pm.1,pm.2,s)) (fun pm ct => f (pm,ct))
      (A pk) qG (hg pk) inj [] (Hist.empty (limit:=cap))
  have m := mean_le _ _ (fun b => mean_le _ _ (fun f => mean_le _ _ (h b f)))
  simpa only [mean_const,UCandidateAverage.mean_sum,expectedVisits] using m

/-- The induced public subdistribution on users, including the zero-query case. -/
def selection (enc : PK → M → R → C) (cap qG : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) : ℝ :=
  if Function.Injective pk then expectedVisits enc cap A pk i / qG else 0

theorem selection_nonneg (enc : PK → M → R → C) (cap qG : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) :
    0 ≤ selection enc cap qG A pk i := by
  unfold selection
  split
  · exact div_nonneg (expected_nonneg enc cap A pk i) (Nat.cast_nonneg _)
  · exact le_rfl

theorem sum_selection_le (enc : PK → M → R → C) (cap qG : ℕ)
    (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ p, Within UQueryExtraction.gCost (A p) qG) (pk : Fin u → PK) :
    ∑ i, selection enc cap qG A pk i ≤ 1 := by
  by_cases inj : Function.Injective pk
  · simp only [selection,ite_eq_left inj,← Finset.sum_div]
    exact div_le_one_of_le₀ (expected_le enc cap qG A hg pk inj) (Nat.cast_nonneg _)
  · simp [selection,inj]

private theorem scale_mean {X : Type} [Fintype X] (v : X → ℝ) (a : ℝ) :
    mean (fun x => v x * a) = mean v * a := by
  simp only [mean,← Finset.sum_mul,div_mul_eq_mul_div]

/-- Averaging the accumulated failure cost is the same as selecting one
public slot and multiplying its expected cost by the number of slots. -/
theorem weighted_selection (P : STU.Base PK SK C M R) (cap qG : ℕ)
    (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ p, Within UQueryExtraction.gCost (A p) qG)
    (ks : Fin u → PK × SK) (inj : Function.Injective (fun i => (ks i).1)) :
    (mean fun b : Bool => mean fun f : (PK × M) × C × S → K => mean fun G : PK × M × S → R =>
      ∑ i, visits P.enc (fun j => (ks j).1) b (fun pm s => G (pm.1,pm.2,s))
        (fun pm ct => f (pm,ct)) (A (fun j => (ks j).1)) [] (Hist.empty (limit:=cap)) i *
          GHS5.singleWorst P (ks i)) =
      (qG : ℝ) * ∑ i, selection P.enc cap qG A (fun j => (ks j).1) i *
        GHS5.singleWorst P (ks i) := by
  simp only [UCandidateAverage.mean_sum,scale_mean,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let pk := fun j => (ks j).1
  have scale : expectedVisits P.enc cap A pk i = (qG : ℝ) * selection P.enc cap qG A pk i := by
    rw [selection,ite_eq_left inj]
    by_cases zero : qG = 0
    · have lo := expected_nonneg P.enc cap A pk i
      have hi := (Finset.single_le_sum (fun j _ => expected_nonneg P.enc cap A pk j)
        (Finset.mem_univ i)).trans (expected_le P.enc cap qG A hg pk inj)
      simp only [zero,Nat.cast_zero,zero_mul] at hi ⊢
      exact le_antisymm hi lo
    · rw [mul_div_cancel₀ _ (by exact_mod_cast zero : (qG : ℝ) ≠ 0)]
  rw [← mul_assoc]
  exact congrArg (· * GHS5.singleWorst P (ks i)) scale

/-- The error of a public G slot, averaged over key generation. -/
def selectionError (P : STU.Base PK SK C M R) (cap qG : ℕ)
    (A : Theorem8.Attack u PK M S C R K) : ℝ :=
  expect (STEventTrace.keys P.keygen u) fun ks =>
    ∑ i, selection P.enc cap qG A (fun j => (ks j).1) i * GHS5.singleWorst P (ks i)

open private Theorem8.loss_real from Selector.ClassicalWeights

private theorem weighted_le_delta (P : STU.Base PK SK C M R)
    (total : probFailure P.keygen = 0) (f : (Fin u → PK) → Fin u → ℝ)
    (nn : ∀ pk i, 0 ≤ f pk i) (mass : ∀ pk, ∑ i, f pk i ≤ 1) :
    (expect (STEventTrace.keys P.keygen u) fun ks =>
      ∑ i, f (fun j => (ks j).1) i * GHS5.singleWorst P (ks i)) ≤ Theorem8.delta P total u := by
  let _ := STChallenge.finiteSampler R
  rw [Theorem8.Duplicate.risk_mean]
  apply UCandidateAverage.expect_le
  intro ks
  let pk := fun j => (ks j).1
  calc
    _ ≤ ∑ i, f pk i * (setupFailure P ks).toReal := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (nn pk i)
      rw [← Theorem8.loss_real]
      exact ENNReal.toReal_mono (setupFailure_ne_top P ks) (worstMessage_le_setup P ks i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg (mass pk)

/-- Statistical alternative to the one-column DLWE assumption. -/
theorem selectionError_le_worst (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap qG : ℕ) (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ p, Within UQueryExtraction.gCost (A p) qG) :
    selectionError P cap qG A ≤ Theorem8.delta P total u :=
  weighted_le_delta P total _ (selection_nonneg P.enc cap qG A)
    (sum_selection_le P.enc cap qG A hg)

/-- The same statistical comparison for the passive overlap test. -/
theorem overlapError_le_worst [DecidableEq R] [SelectableType K] [SelectableType R]
    (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap q : ℕ) (hq : 0 < q) (dummy : M) (A : Theorem8.Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q) :
    Theorem8.selectedError P cap q dummy A ≤ Theorem8.delta P total u :=
  weighted_le_delta P total _ (Theorem8.selector_nonneg P.enc cap q dummy A)
    (Theorem8.sum_selector_le P.enc cap q dummy A queries hq)

end

open Frodo.Algebraic PKE GHS25.Selector GHSFrodo
open Shift.Frodo (encBlock decBlock columnGap)

variable {d n u bits grid : ℕ} [NeZero u] {W S K : Type}
    [Fintype W] [Nonempty W] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    {e : ℝ} {χ : Shift.Law (Residue d)}
local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- The public G selector uses the same fresh-word one-column DLWE
comparison as the classical overlap test, with its own test functions. -/
theorem selectionError_lwe (sample : W → Residue d) (cap qG : ℕ)
    (A : Theorem8.Attack u (Design d n) Msg S (Body d n) (Coins W n) K)
    (hg : ∀ p, Within UQueryExtraction.gCost (A p) qG)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    let f := selection P.enc cap qG A
    let Q := ClassicalFresh.rule f (selection_nonneg P.enc cap qG A)
      (sum_selection_le P.enc cap qG A hg)
    ∀ (_plain : columnGap χ (Q.experiment χ).test ≤ e)
      (_shifted : ∀ j ∈ F.active, columnGap χ
        ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e),
      selectionError P cap qG A ≤ (1 + 2 * (u:ℝ) * e) * (F.estimate n).delta := by
  intro P f Q plain shifted
  exact ClassicalFresh.selected_rate_lwe sample word f (selection_nonneg P.enc cap qG A)
    (sum_selection_le P.enc cap qG A hg) F plain shifted

end
end Frodo.Security.GHS.ClassicalExplicit
