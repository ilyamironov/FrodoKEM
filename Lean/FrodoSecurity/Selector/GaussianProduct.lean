import Mathlib.Algebra.BigOperators.Field
import Selector.GaussianProductBase
import Selector.GaussianMomentsDefs
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Changing the distribution of a column before testing selection

No discretization of the integer tapes is needed. We apply a power inequality
on the finite support of the numerator. In the reverse direction a residual
with finite support and the sum of two translations dominate each bin.
-/

namespace Frodo.Security.Gaussian
open Finset
noncomputable section

variable {N : ℕ} {K : (Fin N → ℤ) → ℝ} {P Q : ℤ → ℝ}

/-- The weighted power inequality without a normalization assumption. -/
private theorem weighted {ι : Type*} {a : ℕ} (ha : 0 < a)
    (t : Finset ι) (w z : ι → ℝ) (hw : ∀ x ∈ t, 0 ≤ w x) (hz : ∀ x ∈ t, 0 ≤ z x) :
    (∑ x ∈ t, w x * z x) ^ a ≤
    (∑ x ∈ t, w x * z x ^ a) * (∑ x ∈ t, w x) ^ (a - 1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one]
  let W := ∑ x ∈ t, w x
  rcases (sum_nonneg hw).eq_or_lt with he | hp
  · have h0 := (sum_eq_zero_iff_of_nonneg hw).mp he.symm
    simp [sum_eq_zero (s := t) (f := fun x ↦ w x * z x)
      (fun x hx ↦ by rw [h0 x hx, zero_mul]),
      sum_eq_zero (s := t) (f := fun x ↦ w x * z x ^ (a+1))
      (fun x hx ↦ by rw [h0 x hx, zero_mul])]
  have hw1 : ∑ x ∈ t, w x / W = 1 := by rw [← sum_div, div_self hp.ne']
  have h := Real.pow_arith_mean_le_arith_mean_pow t (fun i ↦ w i / W) z
    (fun x hx ↦ div_nonneg (hw x hx) hp.le) hw1 hz (a + 1)
  simp only [div_mul_eq_mul_div, ← sum_div, div_pow] at h
  rw [div_le_iff₀ (pow_pos hp _), pow_succ W, mul_comm (W ^ a) W, ← mul_assoc,
    div_mul_cancel₀ _ hp.ne'] at h
  exact h

/-- Product Hölder inequality on the event selected by K. The numerator P
may be a subprobability mass. The reference Q may have infinite support. -/
theorem prob_pow_le {s : Finset ℤ} {a : ℕ} {M : ℝ}
    (ha : 0 < a) (hK : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hP : ∀ k, 0 ≤ P k) (hQ : ∀ k, 0 ≤ Q k) (hQpos : ∀ k ∈ s, 0 < Q k)
    (hQs : Summable Q) (hs : ∀ k ∉ s, P k = 0)
    (hm : ∑ k ∈ s, Q k * (P k / Q k) ^ a ≤ M) :
    prob N K P ^ a ≤ M ^ N * prob N K Q ^ (a - 1) := by
  let t := Fintype.piFinset (fun _ : Fin N ↦ s)
  let w := fun x ↦ K x * ∏ i, Q (x i)
  let z := fun x : Fin N → ℤ ↦ ∏ i, (P (x i) / Q (x i))
  have hw (x) : 0 ≤ w x := mul_nonneg (hK x) (prod_nonneg fun i _ ↦ hQ (x i))
  have hz (x) : 0 ≤ z x := prod_nonneg fun i _ ↦ div_nonneg (hP (x i)) (hQ (x i))
  have hsum : prob N K P = ∑ x ∈ t, w x * z x := by
    unfold prob
    rw [tsum_eq_sum (s := t)]
    · refine sum_congr rfl fun x hx ↦ ?_
      dsimp [w,z]
      rw [mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      rw [mul_div_cancel₀ _ (hQpos (x i) (Fintype.mem_piFinset.mp hx i)).ne']
    · intro x hx
      simp only [t, Fintype.mem_piFinset, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [prod_eq_zero (mem_univ i) (hs (x i) hi), mul_zero]
  have hmoment : (∑ x ∈ t, w x * z x ^ a) ≤ M ^ N := by
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun k _ ↦
      mul_nonneg (hQ k) (pow_nonneg (div_nonneg (hP k) (hQ k)) _)) hm N)
    rw [sum_pow']
    refine sum_le_sum fun x _ ↦ ?_
    dsimp [w,z]
    rw [mul_assoc, ← prod_pow, ← prod_mul_distrib]
    exact mul_le_of_le_one_left
      (prod_nonneg fun i _ ↦ mul_nonneg (hQ (x i)) (pow_nonneg
        (div_nonneg (hP (x i)) (hQ (x i))) _)) (hK1 x)
  rw [hsum]
  apply (weighted ha t w z (fun x _ ↦ hw x) (fun x _ ↦ hz x)).trans
  have hwle : ∑ x ∈ t, w x ≤ prob N K Q :=
    (summable_prob hK hK1 hQ hQs).sum_le_tsum t fun x _ ↦ hw x
  exact mul_le_mul hmoment (pow_le_pow_left₀ (sum_nonneg fun i _ ↦ hw i) hwle _)
    (pow_nonneg (sum_nonneg fun i _ ↦ hw i) _)
    ((sum_nonneg fun i _ ↦ mul_nonneg (hw i) (pow_nonneg (hz i) _)).trans hmoment)

variable {ψ χ : ℤ → ℝ} {d : ℤ} {h : ℝ}

/-- The residual may vanish away from a finite interval. This telescope
still charges one signed shift at a time on the entire integer lattice. -/
private theorem telescope (x : Fin N → ℤ) (t : Finset (Fin N))
    (hψ : ∀ k, 0 ≤ ψ k) (hh : 0 ≤ h) :
    ∏ i ∈ t, ψ (x i) ≤ ∏ i ∈ t, residual ψ d h (x i) +
      h * ∑ i ∈ t, (ψ (x i - d) + ψ (x i + d)) * ∏ j ∈ t.erase i, ψ (x j) := by
  have hres (k) : 0 ≤ residual ψ d h k := le_max_right _ _
  have hres' (k) : residual ψ d h k ≤ ψ k :=
    max_le (sub_le_self _ (mul_nonneg hh (add_nonneg (hψ _) (hψ _)))) (hψ _)
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi]
    have heq :
        ∑ a ∈ s, (ψ (x a - d) + ψ (x a + d)) * ∏ j ∈ (insert i s).erase a, ψ (x j) =
        ψ (x i) * ∑ a ∈ s, (ψ (x a - d) + ψ (x a + d)) * ∏ j ∈ s.erase a, ψ (x j) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha ↦ ?_
      have hia : i ≠ a := fun he ↦ hi (he.symm ▸ ha)
      rw [erase_insert_of_ne hia, prod_insert (fun h ↦ hi (mem_of_mem_erase h)), mul_left_comm]
    rw [heq]
    have hp : ∏ j ∈ s, residual ψ d h (x j) ≤ ∏ j ∈ s, ψ (x j) :=
      prod_le_prod₀ (fun j _ ↦ hres _) (fun j _ ↦ hres' _)
    have hd : ψ (x i) - residual ψ d h (x i) ≤ h * (ψ (x i - d) + ψ (x i + d)) :=
      sub_le_comm.mpr (le_max_left _ _)
    have hu := mul_le_mul hd hp (prod_nonneg fun j _ ↦ hres _)
      (mul_nonneg hh (add_nonneg (hψ _) (hψ _)))
    apply (mul_le_mul_of_nonneg_left ih (hψ _)).trans
    linarith only [hu]

/-- Shifting the input of an arbitrary kernel by a fixed integer vector. -/
private theorem summable_shift (hK : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hψ : ∀ k, 0 ≤ ψ k) (hψs : Summable ψ) (v : Fin N → ℤ) :
    Summable (fun x ↦ K x * ∏ i, ψ (x i - v i)) := by
  have hs := summable_prob (K := fun x ↦ K (x + v))
    (fun _ ↦ hK _) (fun _ ↦ hK1 _) hψ hψs
  have h := (Equiv.summable_iff (Equiv.addRight (-v))).mpr hs
  simpa only [Function.comp_def, Equiv.coe_addRight, neg_add_cancel_right,
    Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using h

/-- Translation by a displacement along one coordinate. -/
private def deltaAt (i : Fin N) (d : ℤ) : Fin N → ℤ := fun j ↦ if j = i then d else 0

private theorem prod_deltaAt (ψ : ℤ → ℝ) (i : Fin N) (d : ℤ) (x : Fin N → ℤ) :
    ∏ j, ψ (x j - deltaAt i d j) =
    ψ (x i - d) * ∏ j ∈ univ.erase i, ψ (x j) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [deltaAt, ↓reduceIte]
  congr 1
  exact prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]

private theorem shifts_eq (ψ : ℤ → ℝ) (K : (Fin N → ℤ) → ℝ) (d : ℤ) (x : Fin N → ℤ) :
    K x * ∑ i, (ψ (x i - d) + ψ (x i + d)) * ∏ j ∈ univ.erase i, ψ (x j) =
    ∑ i, ((K x * ∏ j, ψ (x j - deltaAt i d j)) +
         (K x * ∏ j, ψ (x j - deltaAt i (-d) j))) := by
  simp_rw [prod_deltaAt, sub_neg_eq_add, mul_sum, add_mul, mul_add]

private theorem summable_shiftSum (hK : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hψ : ∀ k, 0 ≤ ψ k) (hψs : Summable ψ) (d : ℤ) :
    Summable (fun x ↦ K x * ∑ i, (ψ (x i - d) + ψ (x i + d)) *
      ∏ j ∈ univ.erase i, ψ (x j)) := by
  simp_rw [shifts_eq]
  exact summable_sum fun i _ ↦
    (summable_shift hK hK1 hψ hψs _).add (summable_shift hK hK1 hψ hψs _)

/-- Gaussian selection is controlled by the ordinary experiment plus
one signed translation. This bound uses no reverse Gaussian-to-Frodo
absolute continuity assumption. -/
theorem prob_reverse {s : Finset ℤ} {a : ℕ} {M u B : ℝ}
    (ha : 0 < a) (hK : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hψ : ∀ k, 0 ≤ ψ k) (hψs : Summable ψ) (hh : 0 ≤ h)
    (hχ : ∀ k, 0 ≤ χ k) (hχp : ∀ k ∈ s, 0 < χ k) (hχs : Summable χ)
    (hs : ∀ k ∉ s, residual ψ d h k = 0)
    (hm : ∑ k ∈ s, χ k * (residual ψ d h k / χ k) ^ a ≤ M)
    (hu : 0 < u) (hB : 0 ≤ B) (hmB : u * M ^ N ≤ B ^ a)
    (hord : prob N K χ ≤ 1 / u) :
    prob N K ψ ≤ B / u + h * shiftSum N K ψ d := by
  have hb (k) : 0 ≤ residual ψ d h k := le_max_right _ _
  have hM : 0 ≤ M := (sum_nonneg fun k _ ↦
    mul_nonneg (hχ k) (pow_nonneg (div_nonneg (hb k) (hχ k)) _)).trans hm
  have hbB : prob N K (residual ψ d h) ≤ B / u := by
    apply le_of_pow_le_pow_left₀ ha.ne' (div_nonneg hB hu.le)
    apply (prob_pow_le ha hK hK1 hb hχ hχp hχs hs hm).trans
    calc
      _ ≤ M ^ N * (1 / u) ^ (a - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prob_nonneg hK hχ) hord _)
          (pow_nonneg hM _)
      _ = (u * M ^ N) / u ^ a := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        rw [Nat.succ_sub_one, div_pow, one_pow, pow_succ]
        field_simp
      _ ≤ (B / u) ^ a := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right hmB (pow_nonneg hu.le _)
  have hbs : Summable (residual ψ d h) := summable_of_ne_finset_zero hs
  have hsum := (summable_shiftSum hK hK1 hψ hψs d).mul_left h
  have hres := summable_prob hK hK1 hb hbs
  calc
    _ ≤ prob N K (residual ψ d h) + h * shiftSum N K ψ d := by
      unfold prob shiftSum
      rw [← tsum_mul_left, ← hres.tsum_add hsum]
      apply Summable.tsum_le_tsum _ (summable_prob hK hK1 hψ hψs) (hres.add hsum)
      intro x
      apply (mul_le_mul_of_nonneg_left (telescope (d := d) x univ hψ hh) (hK x)).trans
      rw [mul_add, mul_left_comm (K x) h]
    _ ≤ _ := add_le_add_left hbB _

end
end Frodo.Security.Gaussian
