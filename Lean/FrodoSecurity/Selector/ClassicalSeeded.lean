import Selector.ClassicalTable
import Selector.ClassicalAverage

/-! # Classical implicit rejection with a shared ideal table

The selector uses the original key-access budget. No reversible CPA monitor
is used in this PKE-level theorem. The public selector implementation and
its independent-tape law are explicit premises. -/
namespace Frodo.Security.GHSFrodo
open Frodo.Algebraic PKE GHS25.Selector GHS GHS.Theorem8
open Games OracleComp USimulation UChallenge
open Shift.Frodo (Rule encBlock decBlock columnGap keyTapes)
open DeferredSampling (mean)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 10000

variable {d n u bits grid qXOF : ℕ} [NeZero u] {W S K Ω I R H : Type}
    [Fintype W] [Nonempty W] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    [Fintype Ω] [Fintype I] [Nonempty I] [Fintype R] [Nonempty R] [Fintype H]
    {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- The PKE term is the average absolute bias for the fixed-table PKE.
The bound on selection uses the general query estimate of SeedPrefix. -/
theorem classical_seeded_selector (sample : W → Residue d)
    [SelectableType K] [SelectableType R]
    [∀ j, SelectableType ((STU.Oracles (Design d n × Msg) S (Body d n) R K).range j)]
    (cap q qH qD t : ℕ) (hq : 0 < q) (dummy : Msg)
    (A : Table W I R n → Theorem8.Attack u (Design d n) Msg S (Body d n) R K)
    (queries : ∀ T p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A T p) q)
    (hh : ∀ T p, Within UQueryExtraction.fCost (A T p) qH)
    (hd : ∀ T p, Within UQueryExtraction.dCost (A T p) qD)
    (model : SeedPrefix.Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hf : model.failure = Shift.Frodo.failure sample bits)
    (Q : Rule (Fin u) d n)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (publicLaw : ∀ v i, SeedPrefix.mass model v i =
      ((Shift.Law.uniform (Shift.Frodo.Design (Residue d) n)).iid (Fin u)).avg
        (fun A => Q.choose A ((Q.experiment χ).columns A
          (SeedPrefix.tapes (keyTapes sample) v)) i))
    (plain : columnGap χ (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, columnGap χ
      ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    let f := fun T => selector (P T).enc cap q dummy (A T)
    let D := SeedPrefix.price u (Fintype.card I) (Fintype.card R) qXOF B δ₁ e (F.estimate n).delta
    ∀ (_total : ∀ T, probFailure (P T).keygen = 0)
      (ok : ∀ T, probFailure (runROM (indCCA (kem (P T)) u cap (A T))) = 0)
      (_reported : ∀ (T : Table W I R n) (k : Fin u → I) (i : Fin u),
        Seed.E model.μ (fun w => SeedPrefix.choose model w (fun j => T (.inl (k j)))
          (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
        ClassicalTable.publicOutput sample f T k i),
    ∃ (E : Table W I R n → Lemma2.BaseTest u (Design d n) Msg (Body d n))
      (legal : ∀ T, probFailure (Lemma2.experiment (P T) cap (E T)) = 0),
      2 * mean (fun T => advantage (runROM (indCCA (kem (P T)) u cap (A T))) (ok T)) ≤
        2 * mean (fun T => advantage (Lemma2.experiment (P T) cap (E T)) (legal T)) +
        Theorem7.saltCost u cap q t (Fintype.card Msg) (Fintype.card S) +
        (q:ℝ) * D + mean (fun T => keyCollision (P T) u) +
        (qH:ℝ)/Fintype.card Msg + replay u cap qD (Fintype.card Msg) (Fintype.card S) := by
  intro P f D total ok reported
  exact direct_average P total cap q qH qD t hq dummy A queries hh hd ok D
    (ClassicalTable.selected_rate_lwe model sample f word hf reported Q F publicLaw plain shifted)

end
end Frodo.Security.GHSFrodo
