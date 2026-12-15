import Selector.ClassicalVisits
import Selector.ClassicalImplementation

/-!
# Generating the selector from counted public visits

A plan specifies a family of expected visit counts over a tagged table.
Its three indices bound arbitrary table calls, local encryption calls
and reported visits. Random choices are independent of the table.
-/
namespace GHS25.Selector.ClassicalAccess
open scoped Classical ENNReal
open Frodo.Security.GHS.Theorem7.Selected
noncomputable section

inductive Plan {I R V : Type} {u : ℕ} :
    ℕ → ℕ → ℕ → ((I ⊕ R → V) → Fin u → ℝ≥0∞) → Prop where
  | zero {b e q : ℕ} : Plan b e q (fun _ _ => 0)
  | random {b e q : ℕ} {X : Type} [Fintype X] (d : ProbComp X)
      {f : X → (I ⊕ R → V) → Fin u → ℝ≥0∞}
      (next : ∀ x, Plan b e q (f x)) :
      Plan b e q (fun T => avg d (fun x => f x T))
  | tagged {b e q : ℕ} (x : I ⊕ R) {f : V → (I ⊕ R → V) → Fin u → ℝ≥0∞}
      (next : ∀ v, Plan b e q (f v)) :
      Plan (b+1) e q (fun T => f (T x) T)
  | localEnc {b e q : ℕ} (r : R) {f : V → (I ⊕ R → V) → Fin u → ℝ≥0∞}
      (next : ∀ v, Plan b e q (f v)) :
      Plan b (e+1) q (fun T => f (T (.inr r)) T)
  | visit {b e q : ℕ} (p : Fin u → Prop) (unique : ∀ i j, p i → p j → i = j)
      {f : (I ⊕ R → V) → Fin u → ℝ≥0∞}
      (next : Plan b e q f) :
      Plan b e (q+1) (fun T i => (if p i then 1 else 0) + f T i)
  | weaken {b e q b' e' q' : ℕ} {f : (I ⊕ R → V) → Fin u → ℝ≥0∞}
      (next : Plan b e q f) (hb : b ≤ b') (he : e ≤ e') (hq : q ≤ q') :
      Plan b' e' q' f

open OracleComp

variable {I R V : Type} {u b e q : ℕ}
  {f : (I ⊕ R → V) → Fin u → ℝ≥0∞}

/-- At most q visits can be reported for a given user. Random choices may
abort, in which case they add no visits to the expectation. -/
theorem Plan.bound (h : Plan b e q f) (T : I ⊕ R → V) (i : Fin u) :
    f T i ≤ (q : ℝ≥0∞) := by
  induction h with
  | zero => exact zero_le
  | @random b e q X fx d f next ih =>
    unfold avg
    calc
      _ ≤ ∑' x, probOutput d x * (q : ℝ≥0∞) :=
        tsum_le_tsum (fun x => mul_le_mul_right (ih x) _)
      _ ≤ (q : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' tsum_probOutput_le_one
  | tagged x _ ih => exact ih (T x)
  | localEnc r _ ih => exact ih (T (.inr r))
  | visit p _ _ ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ≥0∞)]
    exact add_le_add (by split <;> simp) ih
  | weaken _ _ _ hq ih => exact ih.trans (Nat.cast_le.mpr hq)

theorem Plan.finite (h : Plan b e q f) (T : I ⊕ R → V) (i : Fin u) :
    f T i ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top q) (h.bound T i)

end
end GHS25.Selector.ClassicalAccess
