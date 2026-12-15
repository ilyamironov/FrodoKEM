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
open DeferredSampling (mean)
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

/-- Classical implicit rejection with shared ideal seed expansion.
The first output is the public rule used by the two one-column test
families. Its choice probabilities are those of the actual visit
selector averaged over one independent persistent table. -/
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
    ∃ Q : Shift.Frodo.Rule (Fin u) d n,
      (∀ A Y i, Q.choose A Y i = ClassicalTable.averaged f
        (fun j => (A j, fun a => Y (j,a))) i) ∧
    ∀ (_plain : columnGap χ (Q.experiment χ).test ≤ e)
      (_shifted : ∀ j ∈ F.active, columnGap χ
        ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e)
      (_total : ∀ T, probFailure (P T).keygen = 0)
      (ok : ∀ T, probFailure (runROM (indCCA (kem (P T)) u cap (A T))) = 0),
    ∃ (E : Table W I R n → Lemma2.BaseTest u (Design d n) Msg (Body d n))
      (legal : ∀ T, probFailure (Lemma2.experiment (P T) cap (E T)) = 0),
      2 * mean (fun T => advantage (runROM (indCCA (kem (P T)) u cap (A T))) (ok T)) ≤
        2 * mean (fun T => advantage (Lemma2.experiment (P T) cap (E T)) (legal T)) +
        Theorem7.saltCost u cap q t (Fintype.card Msg) (Fintype.card S) +
        (q:ℝ) * D + mean (fun T => keyCollision (P T) u) +
        (qH:ℝ)/Fintype.card Msg + replay u cap qD (Fintype.card Msg) (Fintype.card S) := by
  intro P f D
  obtain ⟨Ω, inst, proc, same⟩ :=
    selector_procedure (fun pk m _ (v : Cell W n) => encrypt sample (encBlock d bits) pk m v.2)
      cap dummy A budget
  have reported : ∀ T pk i, proc.output T pk i = f T pk i := same
  refine ⟨proc.rule, ?_, ?_⟩
  · intro X Y i
    change mean (fun T => proc.output T (fun j => (X j, fun a => Y (j,a))) i) = _
    simp only [reported, ClassicalTable.averaged]
  · intro plain shifted total ok
    exact classical_xof_selector sample cap q qH qD t hq dummy A
      (fun T pk => (budget pk).within T) hh hd proc noise fit word hf F
      plain shifted total ok reported

end
end Frodo.Security.GHSFrodo
