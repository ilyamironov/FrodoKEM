import Selector.ClassicalXOF
import Selector.ClassicalProcedure

/-!
# Classical CCA from the original adversary's query caps

The adversary is one bounded program for all expansion tables. The
selector procedure and its fresh public rule are constructed by the
proof. Only the underlying numerical and LWE bounds are supplied.
-/
namespace Frodo.Security.GHSFrodo
open Frodo.Algebraic PKE GHS25.Selector GHS GHS.Theorem8
open Games OracleComp USimulation UChallenge
open Shift.Frodo (encBlock decBlock columnGap)
open DeferredSampling (mean mean_const mean_le)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 10000

variable {d n u bits grid qXOF : ℕ} [NeZero u] {W S K I R : Type}
    [Fintype W] [Nonempty W] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- Average the public visit probabilities over one independent persistent table.
This fixes the rule used by both one-column tests directly from the adversary. -/
def averagedRule (f : Table W I R n → (Fin u → Design d n) → Fin u → ℝ)
    (nonneg : ∀ T pk i, 0 ≤ f T pk i) (total : ∀ T pk, ∑ i, f T pk i ≤ 1) :
    Shift.Frodo.Rule (Fin u) d n :=
  ClassicalFresh.rule (ClassicalTable.averaged f) (by
    intro pk i
    exact (mean_const (X:=Table W I R n) 0).symm.le.trans
      (mean_le _ _ (fun T => nonneg T pk i))) (by
    intro pk
    unfold ClassicalTable.averaged
    rw [← UCandidateAverage.mean_sum (fun T => f T pk)]
    exact (mean_le _ _ (fun T => total T pk)).trans (mean_const 1).le)

private theorem rule_eq {Q Q' : Shift.Frodo.Rule (Fin u) d n} (h : Q.choose = Q'.choose) :
    Q = Q' := by
  cases Q
  cases Q'
  exact (Shift.Frodo.Rule.mk.injEq ..).mpr h

/-- Classical implicit rejection with shared ideal seed expansion. Both the
fresh public rule and the table-indexed family of PKE tests are fixed. -/
theorem classical_counted_xof (sample : W → Residue d)
    [SelectableType K] [SelectableType R]
    [∀ j, SelectableType ((STU.Oracles (Design d n × Msg) S (Body d n) R K).range j)]
    (cap q qH qD t : ℕ) (hq : 0 < q) (dummy : Msg)
    (A : Table W I R n → Theorem8.Attack u (Design d n) Msg S (Body d n) R K)
    (budget : ∀ pk, XBudget (UQueryExtraction.gCost + UQueryExtraction.fCost)
      qXOF q (fun T => A T pk))
    (hh : ∀ T p, Within UQueryExtraction.fCost (A T p) qH)
    (hd : ∀ T p, Within UQueryExtraction.dCost (A T p) qD)
    (noise : ClassicalAccess.Noise (Fin u) (Cell W n) B δ₁) (fit : Fin u ↪ I)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hf : noise.failure = Shift.Frodo.failure sample bits)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    let f := fun T => selector (P T).enc cap q dummy (A T)
    let D := ClassicalAccess.price u (Fintype.card I) (Fintype.card R) qXOF
      (min (Fintype.card R) (qXOF + (u * cap + q))) B δ₁ e (F.estimate n).delta
    let Q := averagedRule f (fun T => selector_nonneg (P T).enc cap q dummy (A T))
      (fun T => sum_selector_le (P T).enc cap q dummy (A T) (fun pk => (budget pk).within T) hq)
    ∀ (_plain : columnGap χ (Q.experiment χ).test ≤ e)
      (_shifted : ∀ j ∈ F.active, columnGap χ
        ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e)
      (total : ∀ T, probFailure (P T).keygen = 0)
      (ok : ∀ T, probFailure (runROM (indCCA (kem (P T)) u cap (A T))) = 0),
    let E := fun T => selectorTest (P T) cap dummy (A T)
    let legal := fun T => selectorTest_legal (P T) (total T) cap dummy (A T)
    2 * mean (fun T => advantage (runROM (indCCA (kem (P T)) u cap (A T))) (ok T)) ≤
        2 * mean (fun T => advantage (Lemma2.experiment (P T) cap (E T)) (legal T)) +
        Theorem7.saltCost u cap q t (Fintype.card Msg) (Fintype.card S) +
        (q:ℝ) * D + mean (fun T => keyCollision (P T) u) +
        (qH:ℝ)/Fintype.card Msg + replay u cap qD (Fintype.card Msg) (Fintype.card S) := by
  intro P f D Q plain shifted total ok
  obtain ⟨Ω, inst, proc, same⟩ :=
    selector_procedure (fun pk m _ (v : Cell W n) => encrypt sample (encBlock d bits) pk m v.2)
      cap dummy A budget
  have reported : ∀ T pk i, proc.output T pk i = f T pk i := same
  have eq : proc.rule = Q := by
    apply rule_eq
    funext X Y i
    change mean (fun T => proc.output T (fun j => (X j, fun a => Y (j,a))) i) =
      ClassicalTable.averaged f (fun j => (X j, fun a => Y (j,a))) i
    simp only [reported, ClassicalTable.averaged]
  rw [← eq] at plain shifted
  exact classical_xof_selector sample cap q qH qD t hq dummy A
    (fun T pk => (budget pk).within T) hh hd proc noise fit word hf F
    plain shifted total ok reported

end
end Frodo.Security.GHSFrodo
