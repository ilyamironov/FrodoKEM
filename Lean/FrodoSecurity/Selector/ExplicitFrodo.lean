import Selector.ExplicitCCA
import Selector.ExplicitSelection
import SecurityProofs.GHSFrodo.Spread

/-!
# Classical explicit rejection for fresh-word FrodoPKE

Two public selectors appear in the composed proof. The first charges
public G calls in the decapsulation simulation. The second charges
queries of the overlap test on the resulting passive attacker. Each
has its own one-column DLWE tests. A bound on the largest mass of a
single sampled coefficient controls acceptance on a cache miss.
-/
namespace Frodo.Security.GHSFrodo
open Frodo.Algebraic PKE GHS25.Selector GHS GHS.ClassicalExplicit
open Games OracleComp USimulation UChallenge UCCAAverage
open Shift.Frodo (encBlock decBlock columnGap)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {d n u bits grid : ℕ} [NeZero u] {W S K : Type}
    [Fintype W] [Nonempty W] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    {eG eP : ℝ} {χ : Shift.Law (Residue d)}

private theorem fresh_keygen_total {M : Type} (n : ℕ) (sample : W → Residue d)
    (encode : M → Mat d 8 8) (decode : Mat d 8 8 → M) :
    probFailure (scheme n sample encode decode).keygen = 0 := by
  simp [scheme,STU.draw,Games.uniform,probFailure_bind_eq_tsum]

local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- One multi-target encryption test. The coefficients of the two error
bounds reflect the use of doubled win bias in this statement. -/
theorem explicit_fresh_selector (sample : W → Residue d)
    [SelectableType K] [SelectableType (Coins W n)]
    [∀ j, SelectableType ((STU.Oracles (Design d n × Msg) S (Body d n) (Coins W n) K).range j)]
    (cap qG qH qD t : ℕ) (hq : 0 < qG + qH + qD) (dummy : Msg)
    (A : Theorem8.Attack u (Design d n) Msg S (Body d n) (Coins W n) K)
    (hg : ∀ pk, Within UQueryExtraction.gCost (A pk) qG)
    (hh : ∀ pk, Within UQueryExtraction.fCost (A pk) qH)
    (hd : ∀ pk, Within UQueryExtraction.dCost (A pk) qD)
    (legal : Legal cap A)
    (p : ℝ) (atom : ∀ x, (((PMF.uniformOfFintype W).map sample) x).toReal ≤ p)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    let q := qG + qH + qD
    let J := passive P.enc A
    let budget := fun pk => (passive_budget P.enc A qG qH qD hg hh hd pk).1
    let G := ClassicalFresh.rule (selection P.enc cap qG A) (selection_nonneg P.enc cap qG A)
      (sum_selection_le P.enc cap qG A hg)
    let V := ClassicalFresh.rule (Theorem8.selector P.enc cap q dummy J)
      (Theorem8.selector_nonneg P.enc cap q dummy J)
      (Theorem8.sum_selector_le P.enc cap q dummy J budget hq)
    ∀ (_gPlain : columnGap χ (G.experiment χ).test ≤ eG)
      (_gShifted : ∀ j ∈ F.active, columnGap χ
        ((G.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ eG)
      (_pPlain : columnGap χ (V.experiment χ).test ≤ eP)
      (_pShifted : ∀ j ∈ F.active, columnGap χ
        ((V.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ eP),
    let B := Theorem8.selectorTest P cap dummy J
    let ok := Theorem8.selectorTest_legal P (fresh_keygen_total n sample _ _) cap dummy J
    2 * advantage (experiment P cap A false)
        (experiment_total P (fresh_keygen_total n sample _ _) cap A false legal) ≤
        2 * advantage (Lemma2.experiment P cap B) ok +
        Theorem7.saltCost u cap q t (Fintype.card Msg) (Fintype.card S) +
        (q:ℝ) * ((1 + 2 * (u:ℝ) * eP) * (F.estimate n).delta) +
        Theorem8.keyCollision P u + ((qH + qD : ℕ) : ℝ) / Fintype.card Msg +
        Theorem8.replay u cap 0 (Fintype.card Msg) (Fintype.card S) +
        2 * ((qG:ℝ) * ((1 + 2 * (u:ℝ) * eG) * (F.estimate n).delta) +
          (qD:ℝ) * p^(8*(n+8)) + Theorem8.keyCollision P u) := by
  intro P q J budget G V gPlain gShifted pPlain pShifted
  have total : probFailure P.keygen = 0 := fresh_keygen_total n sample _ _
  have pos : 0 ≤ p := ENNReal.toReal_nonneg.trans (atom 0)
  have bound := ClassicalExplicit.to_indCPA P total cap qG qH qD t hq dummy A
    hg hh hd legal _ (pow_nonneg pos _) (spreadAll n sample _ _ p atom)
  have gPrice := selectionError_lwe sample cap qG A hg word F gPlain gShifted
  have pPrice : Theorem8.selectedError P cap q dummy J ≤
      (1 + 2 * (u:ℝ) * eP) * (F.estimate n).delta :=
    ClassicalFresh.selected_rate_lwe sample word (Theorem8.selector P.enc cap q dummy J)
      (Theorem8.selector_nonneg P.enc cap q dummy J)
      (Theorem8.sum_selector_le P.enc cap q dummy J budget hq) F pPlain pShifted
  refine bound.trans (add_le_add ?_ ?_)
  · exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left pPrice (Nat.cast_nonneg q))) le_rfl) le_rfl) le_rfl
  · exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left gPrice (Nat.cast_nonneg qG)) le_rfl) le_rfl) (by norm_num)

end
end Frodo.Security.GHSFrodo
