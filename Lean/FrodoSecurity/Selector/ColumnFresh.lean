import Selector.ColumnSum
import Selector.ColumnContrast

/-! Average the signed differences using the deterministic certificate
weights. The single test receives one column and runs one chosen branch.
In particular, there is no best-frequency advice. -/
noncomputable section
namespace GHS25.Selector
open Shift Shift.Law
open scoped Classical

variable {H X J I M Y : Type} [Fintype H] [Fintype X] [Fintype J] [Fintype I] [Fintype M]
  [Fintype Y] [Nonempty I] [Nonempty M] [DecidableEq I] [DecidableEq J]
  [AddCommGroup X] [AddCommGroup Y] {N : ℕ}
  (μ : Law H) (E : H → Experiment I (Fin 8) M (Fin N → X) Y)
  {χ : Law X} {h : (Fin N → X) → ℝ}


/-- A reduction with one explicit test for the whole sum. -/
theorem fresh_contrast (F : Estimate J χ (Fintype.card I) h)
    (law : ∀ a, (E a).χ = χ.iid (Fin N))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d)
    (p : Tapes I X N → I → ℝ) (hp : ∀ t i, p t i ≤ 8 * ∑ c, h (t (i,c))) :
    μ.avg (fun a => (E a).risk p) ≤
      (1 + 2 * Fintype.card I * jointGap μ E (contrast E F.shifts F.mix)) * F.delta := by
  have hu : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let K := fun x => μ.avg (fun a => (E a).K x)
  have hb (x) : 0 ≤ K x ∧ K x ≤ 1 := μ.avg_bounds fun a => (E a).K_bounds x
  have hex : (∑ j, F.mix j * F.excess K j) ≤
      2 * jointGap μ E (contrast E F.shifts F.mix) :=
    contrast_le μ E χ F.shifts F.mix law additive (F.mix_nn hu)
  have rate := (F.weighted_excess K hu (fun x => (hb x).1) (fun x => (hb x).2)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hex (mul_nonneg hu.le (F.total_nn hu))))
  apply (μ.avg_mono fun a => (E a).risk_le χ (law a) h p hp).trans
  simp only [← mul_avg, avg_sum, ← avg_mul]
  rw [F.delta_total]
  refine (mul_le_mul_of_nonneg_left rate (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
  ring

end GHS25.Selector
