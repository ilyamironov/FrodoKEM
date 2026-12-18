import Selector.Column
import Selector.Product
import Mathlib.Analysis.MeanInequalities

/-! A single product change of law. There is no grid and we do not replace
`(1 + 2u ε)^(1 - 1/α)` by its linear upper bound. An approximation can fail
on some columns: pay its expected positive part, not its worst error. -/
namespace GHS25.Selector.OneShift
open Shift Finset
noncomputable section
variable {X : Type} [Fintype X] [AddCommGroup X] {m : ℕ}

/-- Free parameters of the numerical bound. Only ν is used in the test. -/
structure Parameters (X : Type) [Fintype X] [AddCommGroup X] where
  ν : Law X
  positive : 0 < ν.mass 0
  α : ℝ
  order : 1 < α
  c : ℝ
  c_nn : 0 ≤ c
  w : X → ℝ
  w_nn : ∀ x, 0 ≤ w x

namespace Parameters
variable (F : Parameters X) (χ : Law X)

def rho (x : X) := conv χ.mass F.ν.mass x

def ratio (x : X) := χ.mass x * F.w x / F.rho χ x

/-- J is a one-dimensional moment. A zero-mass summand contributes zero. -/
def moment : ℝ := ∑ x, F.rho χ x * F.ratio χ x ^ F.α

def coeff (u : ℝ) (m : ℕ) : ℝ := 64 * F.c * (u * F.moment χ ^ m) ^ F.α⁻¹

def excess (u : ℝ) (r : (Fin m → X) → ℝ) : ℝ :=
  64 * u * (χ.iid (Fin m)).avg (fun v => max (r v - F.c * ∏ i, F.w (v i)) 0)

def price (u : ℝ) (r : (Fin m → X) → ℝ) (ε : ℝ) : ℝ :=
  F.excess χ u r + F.coeff χ u m * (1 + 2*u*ε) ^ (1 - F.α⁻¹)

theorem rho_nn (x : X) : 0 ≤ F.rho χ x := conv_nonneg χ F.ν _

theorem ratio_nn (x : X) : 0 ≤ F.ratio χ x :=
  div_nonneg (mul_nonneg (χ.nonneg _) (F.w_nn _)) (F.rho_nn χ x)

theorem moment_nn : 0 ≤ F.moment χ := sum_nonneg fun x _ =>
  mul_nonneg (F.rho_nn χ x) (Real.rpow_nonneg (F.ratio_nn χ x) _)

theorem coeff_nn {u : ℝ} (hu : 0 ≤ u) (m : ℕ) : 0 ≤ F.coeff χ u m :=
  mul_nonneg (mul_nonneg (by norm_num) F.c_nn)
    (Real.rpow_nonneg (mul_nonneg hu (pow_nonneg (F.moment_nn χ) _)) _)

theorem gamma_nn : 0 ≤ 1 - F.α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ F.order.le)

theorem price_mono {u ε ε' : ℝ} (hu : 0 ≤ u) (r : (Fin m → X) → ℝ) (he : 0 ≤ ε)
    (le : ε ≤ ε') : F.price χ u r ε ≤ F.price χ u r ε' := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (by positivity))) F.gamma_nn) (F.coeff_nn χ hu m))

private theorem product_moment (m : ℕ) :
    ∑ v : Fin m → X, (∏ i, F.rho χ (v i)) * (∏ i, F.ratio χ (v i)) ^ F.α =
      F.moment χ ^ m := by
  rw [moment, Fintype.sum_pow]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib, Real.finsetProd_rpow _ (fun i => F.ratio χ (v i))
    (fun i _ => F.ratio_nn χ _) F.α]

/-- Use `u Q(v) K(v)` as the weight in Hölder. Its total mass is at most
`1 + 2u ε`, whereas its moment is bounded by dropping K entirely. -/
theorem product_bound (K : (Fin m → X) → ℝ) (hk : ∀ v, 0 ≤ K v ∧ K v ≤ 1)
    {u ε : ℝ} (hu : 0 < u)
    (hs : ∑ v, (∏ i, F.rho χ (v i)) * K v ≤ 1/u + 2*ε) :
    u * (∑ v, (∏ i, χ.mass (v i)) * K v * ∏ i, F.w (v i)) ≤
      (1+2*u*ε) ^ (1-F.α⁻¹) * (u * F.moment χ ^ m) ^ F.α⁻¹ := by
  let q := fun v : Fin m → X => ∏ i, F.rho χ (v i)
  let L := fun v : Fin m → X => ∏ i, F.ratio χ (v i)
  have hn (v) : 0 ≤ q v := prod_nonneg fun i _ => F.rho_nn χ _
  have hl (v) : 0 ≤ L v := prod_nonneg fun i _ => F.ratio_nn χ _
  have hw (v) := mul_nonneg hu.le (mul_nonneg (hn v) (hk v).1)
  have total : ∑ v, u * (q v * K v) ≤ 1+2*u*ε := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hs hu.le).trans_eq (by field_simp)
  have mom : ∑ v, u * (q v * K v) * L v ^ F.α ≤ u * F.moment χ ^ m := by
    rw [← F.product_moment χ m, mul_sum]
    apply sum_le_sum
    intro v _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hn v) (hk v).2) (Real.rpow_nonneg (hl v) _)) hu.le
  rw [Product.change χ.nonneg (conv_pos χ F.ν F.positive) F.w K, mul_sum]
  simp_rw [← mul_assoc u (_ * K _) _]
  refine (Real.inner_le_weight_mul_Lp_of_nonneg univ F.order.le _ L hw hl).trans ?_
  have hα : 0 < F.α := zero_lt_one.trans F.order
  exact mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun i _ => hw i) total F.gamma_nn)
    (Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hl i) _))
      mom (inv_nonneg.mpr hα.le))
    (Real.rpow_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hl i) _)) _)
    (Real.rpow_nonneg ((sum_nonneg fun i _ => hw i).trans total) _)

/-- The one-shift inequality for an arbitrary conditional failure kernel. -/
theorem bound (K r : (Fin m → X) → ℝ) (hk : ∀ v, 0 ≤ K v ∧ K v ≤ 1)
    {u ε : ℝ} (hu : 0 < u)
    (hs : ∑ v, (∏ i, F.rho χ (v i)) * K v ≤ 1/u + 2*ε) :
    64 * (u * ∑ v, (∏ i, χ.mass (v i)) * K v * r v) ≤ F.price χ u r ε := by
  let err := fun v => max (r v - F.c * ∏ i, F.w (v i)) 0
  have split : ∑ v, (∏ i, χ.mass (v i)) * K v * r v ≤
      (χ.iid (Fin m)).avg err + F.c * ∑ v, (∏ i, χ.mass (v i)) * K v * ∏ i, F.w (v i) := by
    rw [Law.avg, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have h := sub_le_iff_le_add.mp (le_max_left (r v - F.c * ∏ i, F.w (v i)) 0)
    have hp : 0 ≤ (∏ i, χ.mass (v i)) := prod_nonneg fun i _ => χ.nonneg _
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hp (hk v).1)).trans ?_
    rw [mul_add, mul_left_comm F.c]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (hk v).2)
      (le_max_right _ _)) le_rfl
  have prod := F.product_bound χ K hk hu hs
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left split hu.le)
    (by norm_num : (0:ℝ) ≤ 64)).trans ?_
  unfold price excess coeff
  change 64 * (u * ((χ.iid (Fin m)).avg err + F.c * _)) ≤ 64*u*(χ.iid (Fin m)).avg err + _
  rw [mul_add, mul_add, ← mul_assoc, mul_left_comm u F.c, ← mul_assoc 64 F.c, mul_assoc (64*F.c),
      mul_comm ((u * F.moment χ ^ m) ^ F.α⁻¹)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left prod (mul_nonneg (by norm_num) F.c_nn))

end Parameters
end
end GHS25.Selector.OneShift
