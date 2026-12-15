import Selector.ClassicalReference
import Selector.ClassicalAverage

/-!
# Sharp classical shared-table bound for implicit rejection

A public procedure with a bounded adaptive lookup tree must implement
the selector on each table and public key vector. The same procedure
induces the fresh LWE rule. Internal encryption-only lookups have a
budget of one per challenge slot and one per public hash slot.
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

variable {d n u bits grid qXOF : ℕ} [NeZero u] {W S K Ω I R : Type}
    [Fintype W] [Nonempty W] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    [Fintype Ω] [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- The bound uses one PKE test per fixed table. Both absolute biases
are averaged over tables. The implementation premise is an equality of
public output probabilities, with no failure or hiding bound as input. -/
theorem classical_xof_selector (sample : W → Residue d)
    [SelectableType K] [SelectableType R]
    [∀ j, SelectableType ((STU.Oracles (Design d n × Msg) S (Body d n) R K).range j)]
    (cap q qH qD t : ℕ) (hq : 0 < q) (dummy : Msg)
    (A : Table W I R n → Theorem8.Attack u (Design d n) Msg S (Body d n) R K)
    (queries : ∀ T p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A T p) q)
    (hh : ∀ T p, Within UQueryExtraction.fCost (A T p) qH)
    (hd : ∀ T p, Within UQueryExtraction.dCost (A T p) qD)
    (proc : ClassicalTable.Procedure Ω I R (Cell W n) (Design d n) (Fin u) qXOF (u * cap + q))
    (noise : ClassicalAccess.Noise (Fin u) (Cell W n) B δ₁) (fit : Fin u ↪ I)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hf : noise.failure = Shift.Frodo.failure sample bits)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (plain : columnGap χ (proc.rule.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, columnGap χ
      ((proc.rule.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    let f := fun T => selector (P T).enc cap q dummy (A T)
    let D := ClassicalAccess.price u (Fintype.card I) (Fintype.card R) qXOF
      (min (Fintype.card R) (qXOF + (u * cap + q))) B δ₁ e (F.estimate n).delta
    ∀ (_total : ∀ T, probFailure (P T).keygen = 0)
      (ok : ∀ T, probFailure (runROM (indCCA (kem (P T)) u cap (A T))) = 0)
      (_reported : ∀ T pk i, proc.output T pk i = f T pk i),
    ∃ (E : Table W I R n → Lemma2.BaseTest u (Design d n) Msg (Body d n))
      (legal : ∀ T, probFailure (Lemma2.experiment (P T) cap (E T)) = 0),
      2 * mean (fun T => advantage (runROM (indCCA (kem (P T)) u cap (A T))) (ok T)) ≤
        2 * mean (fun T => advantage (Lemma2.experiment (P T) cap (E T)) (legal T)) +
        Theorem7.saltCost u cap q t (Fintype.card Msg) (Fintype.card S) +
        (q:ℝ) * D + mean (fun T => keyCollision (P T) u) +
        (qH:ℝ)/Fintype.card Msg + replay u cap qD (Fintype.card Msg) (Fintype.card S) := by
  intro P f D total ok reported
  exact direct_average P total cap q qH qD t hq dummy A queries hh hd ok D
    (proc.selected_rate noise fit sample word hf f reported F plain shifted)

end
end Frodo.Security.GHSFrodo
