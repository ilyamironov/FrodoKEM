import Selector.ColumnWeights

/-! A single signed sum of changes in selection probability suffices.
This step performs the frequency sum before taking any absolute value. -/
noncomputable section
namespace GHS25.Selector
open Shift Finset
open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] [AddCommGroup X]
  {N : ℕ} {χ : Law X} {u : ℝ} {h : (Fin N → X) → ℝ}
  (F : Estimate J χ u h)

namespace Estimate
variable (K : (Fin N → X) → ℝ)

def excess (j : J) : ℝ :=
  (∑ z, (∏ i, conv χ.mass (F.shifts j).mass (z i)) * K z) - 1/u

private theorem per_frequency (hu : 0 < u) (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (j : J) :
    F.coeff j * (u * (∑ x, (∏ i, χ.mass (x i)) * K x * (∏ i, F.mark j (x i)))) ≤
      F.part j + u * F.total * (F.mix j * F.excess K j) := by
  rw [← mul_assoc _ _ (F.excess K j), mul_assoc u F.total, F.total_mix hu]
  by_cases hj : F.useShift j
  · have act := hj.1
    have h := Product.affine χ.nonneg (conv_nonneg χ (F.shifts j))
      (conv_pos χ (F.shifts j) (F.positive j act)) (F.mpos j)
      hk hk1 F.order hu (F.Upos j act) (F.npos j act) (F.moment j act) (F.root j act)
    refine le_trans (mul_le_mul_of_nonneg_left h (F.cpos j)) ?_
    simp only [slope, part, ite_eq_left hj, excess]
    exact le_of_eq (by ring)
  · simp only [slope, part, ite_eq_right hj, mul_zero, zero_mul, add_zero, directCost]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Product.raw χ.nonneg (F.mpos j) hk1) hu.le) (F.cpos j)

theorem weighted_excess (hu : 0 < u) (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1) :
    u * (∑ x, (∏ i, χ.mass (x i)) * K x * h x) ≤
      F.total + u * F.total * (∑ j, F.mix j * F.excess K j) := by
  calc
    _ ≤ u * (∑ x, (∏ i, χ.mass (x i)) * K x *
        (∑ j, F.coeff j * ∏ i, F.mark j (x i))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (F.env x)
          (mul_nonneg (prod_nonneg fun i _ => χ.nonneg (x i)) (hk x))) hu.le
    _ = ∑ j, F.coeff j * (u * (∑ x, (∏ i, χ.mass (x i)) * K x *
        (∏ i, F.mark j (x i)))) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, (F.part j + u * F.total * (F.mix j * F.excess K j)) :=
      sum_le_sum fun j _ => F.per_frequency K hu hk hk1 j
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; rfl

end Estimate
end GHS25.Selector
