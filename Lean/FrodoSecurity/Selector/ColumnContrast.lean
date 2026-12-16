import Selector.FigureJointCore

/-! One column test for a mixture of shifts. For a chosen frequency,
flip a fair coin between the shifted test and the complement of the
ordinary test. The two tests have the same mean on a uniform column. -/
noncomputable section
namespace GHS25.Selector
open Shift Shift.Law

variable {H X J I M Y : Type} [Fintype H] [Fintype X] [Fintype J] [Fintype I] [Fintype M]
  [Fintype Y] [Nonempty I] [Nonempty M] [DecidableEq I]
  [AddCommGroup X] [AddCommGroup Y] {N : ℕ}
  (μ : Law H) (E : H → Experiment I (Fin 8) M (Fin N → X) Y)

/-- The remaining probability when the weights sum to less than one
is assigned to rejection. -/
def contrast (D : J → Law X) (w : J → ℝ) (a : H) (z : M) (y : Y) : ℝ :=
  ∑ j, w j * (((E a).shiftedTest ((D j).iid (Fin N)) z y + 1 - (E a).test z y) / 2)

omit [Fintype H] [Fintype Y] [AddCommGroup X] in
theorem contrast_bounds (D : J → Law X) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hW : ∑ j, w j ≤ 1) (a : H) (z : M) (y : Y) :
    0 ≤ contrast E D w a z y ∧ contrast E D w a z y ≤ 1 := by
  have pair (j : J) :
      let r := ((E a).shiftedTest ((D j).iid (Fin N)) z y + 1 - (E a).test z y) / 2
      0 ≤ r ∧ r ≤ 1 := by
    have h : 0 ≤ (E a).shiftedTest ((D j).iid (Fin N)) z y ∧
        (E a).shiftedTest ((D j).iid (Fin N)) z y ≤ 1 :=
      avg_bounds _ fun _ => (E a).test_bounds _ _
    have b := (E a).test_bounds z y
    dsimp
    constructor <;> linarith
  exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (pair j).1,
    le_trans (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hw j) (pair j).2) hW⟩

private theorem avg_pair {A : Type} [Fintype A] (p : Law A) (f g : A → ℝ) :
    p.avg (fun x => (f x + 1 - g x) / 2) = (p.avg f + 1 - p.avg g) / 2 := by
  simp only [div_eq_mul_inv, ← avg_mul]
  simp only [avg, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, p.total]

omit [Fintype Y] in
private theorem shift_mass (χ D : Law X)
    (law : ∀ a, (E a).χ = χ.iid (Fin N))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d) :
    μ.avg (fun a => (E a).χ.avg (fun x => (uniform M).avg (fun z =>
        (E a).shiftedTest (D.iid (Fin N)) z ((E a).φ z x)))) =
      ∑ z, (∏ i, conv χ.mass D.mass (z i)) * μ.avg (fun a => (E a).K z) := by
  simp only [mul_avg, ← avg_sum]
  apply congrArg (avg μ)
  funext a
  rw [(E a).shifted_real _ (additive a)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [law a]
  exact congrArg (fun b => b * (E a).K z) (conv_product χ.mass D.mass z)

/-- The decision gap is taken after mixing. Opposite signed effects
can cancel, and there is no factor for the number of shifts. -/
theorem contrast_le (χ : Law X) (D : J → Law X) (w : J → ℝ)
    (law : ∀ a, (E a).χ = χ.iid (Fin N))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d)
    (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * ((∑ z, (∏ i, conv χ.mass (D j).mass (z i)) * μ.avg (fun a => (E a).K z)) -
      1 / (Fintype.card I : ℝ))) ≤ 2 * jointGap μ E (contrast E D w) := by
  have ordinary : μ.avg (fun a => (E a).χ.avg (E a).K) ≤ 1 / (Fintype.card I : ℝ) :=
    (μ.avg_mono fun a => (E a).ordinary_le).trans_eq (μ.avg_const _)
  unfold jointGap
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
  unfold contrast
  simp only [avg_sum, ← mul_avg, avg_pair, Experiment.shifted_uniform]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [shift_mass μ E χ (D j) law additive]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ordinary) (hw j)) ?_
  unfold Experiment.K
  exact le_of_eq (by ring)

end GHS25.Selector
