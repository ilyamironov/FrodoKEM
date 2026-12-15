import Selector.ClassicalFresh
import Selector.ClassicalCCA

/-! # Classical GHS25 on FrodoPKE with fresh sampler words

The PKE tester reports a public overlap. The two one-column LWE tests
compare the unshifted and shifted public simulation to the uniform law.
Their common bound is an absolute acceptance gap. -/
namespace Frodo.Security.GHSFrodo
open Frodo.Algebraic PKE GHS25.Selector GHS GHS.Theorem8
open Games OracleComp USimulation UChallenge UCCAAverage
open Shift.Frodo (encBlock decBlock columnGap)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {d n u bits grid : ℕ} [NeZero u] {W S K : Type}
    [Fintype W] [Nonempty W] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    {e : ℝ} {χ : Shift.Law (Residue d)}

local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- For public keys formed with independent uniform matrices and fresh
sampler words. No public-selection likelihood or expected-maximum
estimate is supplied as an assumption. -/
theorem classical_fresh_selector (sample : W → Residue d)
    [SelectableType K] [SelectableType (Coins W n)]
    [∀ j, SelectableType ((STU.Oracles (Design d n × Msg) S (Body d n) (Coins W n) K).range j)]
    (cap q qH qD t : ℕ) (hq : 0 < q) (dummy : Msg)
    (A : Theorem8.Attack u (Design d n) Msg S (Body d n) (Coins W n) K)
    (queries : ∀ p, Within (UQueryExtraction.gCost + UQueryExtraction.fCost) (A p) q)
    (hf : ∀ p, Within UQueryExtraction.fCost (A p) qH)
    (hd : ∀ p, Within UQueryExtraction.dCost (A p) qD)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    let f := selector P.enc cap q dummy A
    let Q := ClassicalFresh.rule f (selector_nonneg P.enc cap q dummy A)
      (sum_selector_le P.enc cap q dummy A queries hq)
    ∀ (_total : probFailure P.keygen = 0)
      (ok : probFailure (runROM (indCCA (kem P) u cap A)) = 0)
      (_plain : columnGap χ (Q.experiment χ).test ≤ e)
      (_shifted : ∀ j ∈ F.active, columnGap χ
        ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e),
    ∃ (B : Lemma2.BaseTest u (Design d n) Msg (Body d n))
      (legal : probFailure (Lemma2.experiment P cap B) = 0),
      2 * advantage (runROM (indCCA (kem P) u cap A)) ok ≤
        2 * advantage (Lemma2.experiment P cap B) legal +
        Theorem7.saltCost u cap q t (Fintype.card Msg) (Fintype.card S) +
        (q:ℝ) * ((1 + 2 * (u:ℝ) * e) * (F.estimate n).delta) +
        keyCollision P u + (qH:ℝ)/Fintype.card Msg +
        replay u cap qD (Fintype.card Msg) (Fintype.card S) := by
  intro P f Q total ok plain shifted
  obtain ⟨B,legal,bound⟩ :=
    direct_selected P total cap q qH qD t hq dummy A queries hf hd ok
  have price : selectedError P cap q dummy A ≤ (1 + 2 * (u:ℝ) * e) * (F.estimate n).delta :=
    ClassicalFresh.selected_rate_lwe sample word f (selector_nonneg P.enc cap q dummy A)
      (sum_selector_le P.enc cap q dummy A queries hq) F plain shifted
  refine ⟨B, legal, bound.trans ?_⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg q))) le_rfl) le_rfl) le_rfl

end
end Frodo.Security.GHSFrodo
