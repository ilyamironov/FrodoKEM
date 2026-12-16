import Selector.Product
import Batteries.Tactic.OpenPrivate

/-! A linear bound in the signed change of selection probability.
Keeping the sign lets the reduction average the shifted experiments
before taking a single absolute distinguishing gap. -/
open Finset

namespace GHS25.Selector.Product
open private Holder.scaled_atom from Selector.Holder

private theorem tangent {Ω : Type*} [Fintype Ω] {p a f : Ω → ℝ} {α : ℕ} {u V : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hf : ∀ x, 0 ≤ f x) (hα : 1 ≤ α) (hu : 0 < u) (hV : 0 ≤ V)
    (hm : ∑ x, p x * f x ^ α ≤ 1 / u * V ^ α) :
    u * (∑ x, p x * a x * f x) ≤
      V * (1 + (((α:ℝ)-1)/α)*u*((∑ x, p x * a x) - 1/u)) := by
  rcases hV.eq_or_lt with hz | hv
  · have hm' : ∑ x, p x * f x ^ α ≤ (∑ x, p x * a x) * V ^ α := by
      apply hm.trans
      rw [← hz, zero_pow (Nat.ne_of_gt hα), mul_zero, mul_zero]
    have h := Holder.normalized hp ha ha1 hf hα (le_of_eq hz) le_rfl hm'
    rw [← hz, mul_zero] at h
    rw [← hz, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hu.le h
  have hα' : 0 < (α:ℝ) := Nat.cast_pos.mpr hα
  have hsum := sum_le_sum (s := univ) fun x _ =>
    Holder.scaled_atom (hp x) (ha x) (ha1 x) (hf x) hv α
  simp only [sum_add_distrib, div_eq_mul_inv, ← mul_sum, ← sum_mul] at hsum
  have hnorm : (∑ x, p x * f x ^ α) * (V ^ α)⁻¹ ≤ 1/u := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos hv _)).mpr hm
  have hbound := hsum.trans (add_le_add le_rfl hnorm)
  rw [← div_eq_mul_inv, mul_comm (α:ℝ)] at hbound
  have h := (div_le_iff₀ hv).mp ((le_div_iff₀ hα').mpr hbound)
  exact (mul_le_mul_of_nonneg_left h hu.le).trans_eq (by field_simp; ring)

variable {X : Type*} [Fintype X] {N α : ℕ}
  {χ ρ m : X → ℝ} {K : (Fin N → X) → ℝ}

/-- The shifted selection probability enters with slope (α−1)/α after
scaling by the number of users. The signed difference is taken from 1/u. -/
theorem affine {u U M : ℝ}
    (hχ : ∀ x, 0 ≤ χ x) (hρ : ∀ x, 0 ≤ ρ x)
    (hpos : ∀ x, 0 < χ x → 0 < ρ x) (hm : ∀ x, 0 ≤ m x)
    (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hα : 1 ≤ α) (hu : 0 < u) (hU : 0 < U) (hM : 0 ≤ M)
    (hmom : ∑ x, ρ x * (χ x * m x / ρ x) ^ α ≤ M ^ α) (hroot : u ≤ U ^ α) :
    u * (∑ x, (∏ i, χ (x i)) * K x * (∏ i, m (x i))) ≤
      U * M^N * (1 + (((α:ℝ)-1)/α)*u*((∑ x, (∏ i, ρ (x i)) * K x) - 1/u)) := by
  rw [change hχ hpos m K]
  let f := fun x => χ x * m x / ρ x
  have hf (x : X) : 0 ≤ f x := div_nonneg (mul_nonneg (hχ x) (hm x)) (hρ x)
  refine tangent (p := fun x : Fin N → X => ∏ i, ρ (x i)) (a := K)
    (f := fun x : Fin N → X => ∏ i, f (x i)) (fun x => prod_nonneg fun i _ => hρ (x i))
    hk hk1 (fun x => prod_nonneg fun i _ => hf (x i)) hα hu
    (mul_nonneg hU.le (pow_nonneg hM N)) ?_
  rw [moment ρ f, mul_pow, ← mul_assoc]
  have h : 1 ≤ 1 / u * U ^ α := (div_mul_cancel₀ 1 hu.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hroot (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h)
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀
    (sum_nonneg fun x _ => mul_nonneg (hρ x) (pow_nonneg (hf x) α)) hmom N

end GHS25.Selector.Product
