import Selector.ClassicalWeights
import Selector.ClassicalCompile
import Selector.ClassicalExtract
import Selector.ClassicalRandom
import Selector.ClassicalRewards

/-!
# The visit selector is a public procedure

The construction follows the attack's own tagged table calls. No path
certificate or output-law equality is requested of the caller.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical ENNReal
noncomputable section

theorem Plan.mix {I R V : Type} [Fintype V] {u b e q : ℕ}
    {f : (I ⊕ R → V) → Fin u → ℝ≥0∞} (h : Plan b e q f) :
    Mix b e (fun T i => (f T i).toReal / q) := by
  induction h with
  | zero => simpa using (Mix.zero (I := I) (R := R) (V := V) (u := u) (b := _) (e := _))
  | random d next ih => exact Mix.random d _ (fun x => (next x).finite) ih
  | @tagged b e q x f _ ih =>
    exact Mix.tagged (f := fun v T i => (f v T i).toReal / q) x ih
  | @localEnc b e q r f _ ih =>
    exact Mix.localEnc (f := fun v T i => (f v T i).toReal / q) r ih
  | visit p unique next ih => exact Mix.visit p unique _ next.finite next.bound ih
  | weaken next hb he hq ih => exact Mix.weaken _ next.bound ih hb he hq

end
end GHS25.Selector.ClassicalAccess

namespace Frodo.Security.GHS.Theorem8
open GHS25.Selector.ClassicalAccess
open Games OracleComp
open GHSFrodo.ClassicalTable
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

variable {I R V PK M S C K : Type} {u b q : ℕ} [NeZero u]
  [Fintype PK] [Fintype M] [Fintype S] [Fintype R] [Fintype V]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S]
  [Nonempty M] [Nonempty S] [Nonempty R]
  [SelectableType K] [SelectableType R]

/-- Count arbitrary table lookups in the original adversary. Local
encryption-only expansion is derived from the public and challenge caps. -/
theorem selector_procedure (enc : PK → M → R → V → C)
    (cap : ℕ) (dummy : M) (A : (I ⊕ R → V) → Attack u PK M S C R K)
    (h : ∀ pk, XBudget (UQueryExtraction.gCost + UQueryExtraction.fCost) b q (fun T => A T pk)) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (proc : Procedure Ω I R V PK (Fin u) b (u * cap + q)),
      ∀ T pk i, proc.output T pk i =
        selector (fun p m r => enc p m r (T (.inr r))) cap q dummy (A T) pk i := by
  refine Mix.procedure (fun T pk i => selector (fun p m r => enc p m r (T (.inr r))) cap q dummy (A T) pk i) ?_
  intro pk
  by_cases inj : Function.Injective pk
  · have plan := Theorem7.Selected.initial_plan enc pk inj (Extract.xbudget cap dummy A pk (h pk)) cap
    simp only [selector, counts, ite_eq_left inj]
    exact plan.mix
  · simp only [selector, counts, ite_eq_right inj, ENNReal.toReal_zero, zero_div]
    exact Mix.zero

end
end Frodo.Security.GHS.Theorem8
