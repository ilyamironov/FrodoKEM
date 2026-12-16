import Selector.FigureSeeded
import SecurityProofs.Shared.DeferredSampling

/-!
# A public selection rule on independent raw buffers

An arbitrary buffer can contain additional unused fields. The proof
requires only its signed column law and an upper bound on its rate.
It keeps the public column map and the failure cost on the same buffer.
-/

open Frodo.Algebraic
open Frodo.Security.DeferredSampling (mean mean_le)
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo

variable {I J X V Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype X]
  [Fintype V] [Fintype Z] [Nonempty Z]

/-- A uniform vector of independent buffers gives the joint column
law, flattened across users and columns. -/
private theorem buffer_law (μ : Law X) (read : V → J → X)
    (law : ∀ f, mean (fun v => f (read v)) = (μ.iid J).avg f)
    (g : (I × J → X) → ℝ) :
    mean (fun v : I → V => g (fun k => read (v k.1) k.2)) = (μ.iid (I × J)).avg g := by
  have mass (y : J → X) :
      (∑ v, (if read v = y then (1:ℝ) else 0) / Fintype.card V) = ∏ j, μ.mass (y j) := by
    rw [← Finset.sum_div]
    refine (law (fun z => if z = y then 1 else 0)).trans ?_
    simp [Law.avg, Law.iid, mul_ite]
  have hit (v : I → V) (t : I × J → X) :
      (∏ i, (if read (v i) = (fun j => t (i,j)) then (1:ℝ) else 0) / Fintype.card V) =
        if (fun k => read (v k.1) k.2) = t then (1:ℝ) / Fintype.card (I → V) else 0 := by
    by_cases h : (fun k : I × J => read (v k.1) k.2) = t
    · subst t
      simp
    · rw [ite_eq_right h]
      have miss : ∃ i, read (v i) ≠ fun j => t (i,j) := by
        by_contra! yes
        exact h (funext fun k => congrFun (yes k.1) k.2)
      obtain ⟨i,hi⟩ := miss
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [Law.avg, Law.iid, Fintype.prod_prod_type, ← mass, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hit]
  simp [ite_mul, mean, ← Finset.mul_sum, div_eq_inv_mul]

private theorem seed_law (f : (I → Z) → ℝ) :
    ((Law.uniform Z).iid I).avg f = mean f := by
  simp only [Law.avg, Law.iid, Law.uniform, Finset.prod_const, Finset.card_univ,
    mean, Fintype.card_fun, Nat.cast_pow, inv_pow, ← Finset.mul_sum, div_eq_inv_mul, mul_one]

variable {D B n L u : ℕ} [NeZero u] {e : ℝ} {χ : Law (Residue D)}

/-- The score of the selected buffer is bounded by the same one-column
tests as the signed-tape experiment, including for seeded matrices. -/
theorem selected_fresh_seeded_lwe (Q : SeedRule (Fin u) Z D n)
    (A : Z → Design (Residue D) n) (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D B) (read v j))
    (F : Certificate χ (Fintype.card (Fin u)) B L)
    (plain : seedColumnGap A χ (Q.experiment A χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, seedColumnGap A χ
      ((Q.experiment A χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, Q.choose z (fun k => response (A (z k.1)) (read (v k.1) k.2)) i * rate (v i))) ≤
      (1 + 2 * Fintype.card (Fin u) * e) * (F.estimate n).delta := by
  let cost := fun (t : Tapes (Fin u) (Residue D) (n+n)) (i : Fin u) =>
    8 * ∑ j, cellRate χ (decode D B) (t (i,j))
  apply le_trans _ (fresh (Q.tests A F plain shifted) cost (fun _ _ => le_rfl))
  rw [Experiment.risk, seed_law]
  apply mean_le
  intro z
  apply le_trans _ (buffer_law (I:=Fin u) (χ.iid (Fin (n+n))) read law
    (fun t => ∑ i, Q.choose z ((Q.experiment A χ).columns z t) i * cost t i)).le
  apply mean_le
  intro v
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound (v i)) (Q.nonneg _ _ _)

end GHS25.Selector.Shift.Frodo
