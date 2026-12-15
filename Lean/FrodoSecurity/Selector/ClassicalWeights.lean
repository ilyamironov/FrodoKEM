import Selector.ClassicalVisits
import SecurityProofs.GHS.BoundedComposition
import SecurityProofs.Quantum.GHS5.Rate

/-! Uniformly sampling a public slot defines a subdistribution on users.
The total failure charge is q times its score against the conditional
per-user failure rates. On duplicate key lists the selector abstains. -/
namespace Frodo.Security.GHS.Theorem8
open Games OracleComp UChallenge USimulation CorrectnessBudget
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000

variable {PK SK C M S R K : Type} {u : ℕ} [NeZero u]
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]
  [SelectableType K] [SelectableType R]

def counts (enc : PK → M → R → C) (cap : ℕ) (dummy : M)
    (A : Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) : ℝ≥0∞ :=
  if Function.Injective pk then
    Theorem7.Selected.visits enc pk (Extract.solver cap dummy A pk)
      (Hist.empty (limit:=cap)) ∅ ∅ i
  else 0

def selector (enc : PK → M → R → C) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) : ℝ :=
  (counts enc cap dummy A pk i).toReal / q

theorem selector_nonneg (enc : PK → M → R → C) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K) (pk : Fin u → PK) (i : Fin u) :
    0 ≤ selector enc cap q dummy A pk i :=
  div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

theorem sum_counts_le (enc : PK → M → R → C) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (pk : Fin u → PK) :
    ∑ i, counts enc cap dummy A pk i ≤ (q:ℝ≥0∞) := by
  by_cases inj : Function.Injective pk
  · simp only [counts, ite_eq_left inj]
    have budget : Within Theorem7.jointCost (Extract.solver cap dummy A pk) q := by
      apply Extract.budget _ _ _ _ (fun _ => rfl) rfl
      rw [Theorem7.jointCost, Extract.charge_joint]
      exact queries pk
    exact Theorem7.Selected.sum_visits_le enc pk _ q budget inj _ _ _
  · simp [counts, inj]

theorem counts_ne_top (enc : PK → M → R → C) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (pk : Fin u → PK) (i : Fin u) :
    counts enc cap dummy A pk i ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top q)
  refine le_trans ?_ (sum_counts_le enc cap q dummy A queries pk)
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

theorem sum_selector_le (enc : PK → M → R → C) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (hq : 0 < q) (pk : Fin u → PK) :
    ∑ i, selector enc cap q dummy A pk i ≤ 1 := by
  have mass := ENNReal.toReal_mono (ENNReal.natCast_ne_top q)
    (sum_counts_le enc cap q dummy A queries pk)
  rw [ENNReal.toReal_sum (fun i _ => counts_ne_top enc cap q dummy A queries pk i),
    ENNReal.toReal_natCast] at mass
  simp only [selector, ← Finset.sum_div]
  exact (div_le_one (by exact_mod_cast hq : (0:ℝ) < q)).mpr mass

theorem weighted_ne_top (P : STU.Base PK SK C M R) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (ks : Fin u → PK × SK) :
    (∑ i, counts P.enc cap dummy A (Extract.pub ks) i *
      worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R)) (ks i)) ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top
    (counts_ne_top P.enc cap q dummy A queries (Extract.pub ks) i) (worstMessage_ne_top P (ks i))

private theorem loss_real (P : STU.Base PK SK C M R) (k : PK × SK) :
    (worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R)) k).toReal =
      GHS5.singleWorst P k := by
  exact congrArg (fun dec : DecidableEq M =>
    letI : DecidableEq M := dec
    (worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R)) k).toReal)
    (Subsingleton.elim (inferInstance : DecidableEq M) (fun a b => Classical.propDecidable (a = b)))

theorem weighted_eq (P : STU.Base PK SK C M R) (cap q : ℕ) (dummy : M)
    (A : Attack u PK M S C R K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (hq : 0 < q) (ks : Fin u → PK × SK) :
    (∑ i, counts P.enc cap dummy A (Extract.pub ks) i *
      worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R)) (ks i)).toReal =
    (q:ℝ) * ∑ i, selector P.enc cap q dummy A (Extract.pub ks) i * GHS5.singleWorst P (ks i) := by
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (weighted_ne_top P cap q dummy A queries ks)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, loss_real P (ks i), selector, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]

end
end Frodo.Security.GHS.Theorem8
