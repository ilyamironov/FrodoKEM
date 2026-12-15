import Selector.Shift

/-!
# Selecting among all eight columns of the same Frodo user

The selector sees the entire vector of public keys. Its output is allowed
to be arbitrarily correlated with those keys. Each of the eight rows has
the same conditional failure probability in a fixed column. A union bound
on the rows and columns suffices even when different columns share coins.
-/
noncomputable section
namespace GHS25.Selector.Shift

open Law

variable {X : Type*} [Fintype X]

section ShiftLaw
variable [AddCommGroup X]

theorem conv_nonneg (χ D : Law X) (z : X) :
    0 ≤ conv χ.mass D.mass z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (χ.nonneg _) (D.nonneg _)

theorem conv_pos (χ D : Law X) (hd : 0 < D.mass 0) (z : X) (hz : 0 < χ.mass z) :
    0 < conv χ.mass D.mass z := by
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun x => χ.mass x * D.mass (z - x))
    (fun x _ => mul_nonneg (χ.nonneg _) (D.nonneg _)) (Finset.mem_univ z))
  simpa only [sub_self] using mul_pos hz hd

end ShiftLaw

namespace Law
variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem mul_avg (p : Law α) (r : ℝ) (f : α → ℝ) :
    r * p.avg f = p.avg (fun x => r * f x) := by
  simp only [avg, Finset.mul_sum, mul_left_comm]

theorem avg_sum (p : Law α) (f : α → ι → ℝ) :
    p.avg (fun x => ∑ j, f x j) = ∑ j, p.avg (fun x => f x j) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_as_avg [Nonempty ι] (f : ι → ℝ) :
    ∑ i, f i = (Fintype.card ι : ℝ) * (uniform ι).avg f := by
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  change ∑ i, f i = _ * ∑ i, 1 / (Fintype.card ι : ℝ) * f i
  rw [← Finset.mul_sum, ← mul_assoc]
  simp [h.ne']

end Law

namespace Experiment

variable {I C M Y : Type*} {N : ℕ} [Fintype I] [Fintype C] [Fintype M]
    [Nonempty I] [Nonempty C] [Nonempty M] [DecidableEq I] [DecidableEq C]

section Shift

variable [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (E : Experiment I C M (Fin N → X) Y)

/-- Apply the filter mass bound to independent shifts on each coordinate. -/
theorem shifted_iid_le_of_mass (χ D : Law X) (hχ : E.χ = χ.iid (Fin N)) {e b : ℝ}
    (hmass : E.χ.avg E.K ≤ b)
    (hφ : ∀ a x d, E.φ a (x + d) = E.φ a x + E.φ a d)
    (hbase : E.gap E.test ≤ e) (hshift : E.gap (E.shiftedTest (D.iid (Fin N))) ≤ e) :
    ∑ z, (∏ i, conv χ.mass D.mass (z i)) * E.K z ≤
      b + 2 * e := by
  refine le_trans (le_of_eq ?_) (E.shifted_le_of_mass (D.iid (Fin N)) hmass hφ hbase hshift)
  apply Finset.sum_congr rfl
  intro z _
  rw [hχ]
  exact congrArg (fun a => a * E.K z) (conv_product χ.mass D.mass z).symm

/-- Two averaged decision tests suffice, with independent coordinate
shifts. The resulting mass factors into one convolution per coordinate. -/
theorem shifted_iid_le (χ D : Law X) (hχ : E.χ = χ.iid (Fin N)) {e : ℝ}
    (hφ : ∀ a x d, E.φ a (x + d) = E.φ a x + E.φ a d)
    (hbase : E.gap E.test ≤ e) (hshift : E.gap (E.shiftedTest (D.iid (Fin N))) ≤ e) :
    ∑ z, (∏ i, conv χ.mass D.mass (z i)) * E.K z ≤
      1 / (Fintype.card I : ℝ) + 2 * e :=
  E.shifted_iid_le_of_mass χ D hχ E.ordinary_le hφ hbase hshift

end Shift

variable (E : Experiment I (Fin 8) M (Fin N → X) Y)

/-- Expected error of the selected user in the genuine experiment.
Abstention contributes zero. The selector only uses the public key vector,
while p may use the secret tapes. -/
def risk (p : (I × Fin 8 → (Fin N → X)) → I → ℝ) : ℝ :=
  ((uniform M).iid I).avg fun A => (E.χ.iid (I × Fin 8)).avg fun t =>
    ∑ i, E.choose A (E.columns A t) i * p t i

/-- Reduction from an arbitrary public selection rule to the conditional
acceptance kernel. The uniform choice of column costs a factor eight and
the row union costs a second factor eight. -/
theorem risk_le (χ : Law X) (hχ : E.χ = χ.iid (Fin N)) (h : (Fin N → X) → ℝ)
    (p : (I × Fin 8 → (Fin N → X)) → I → ℝ)
    (hp : ∀ t i, p t i ≤ 8 * ∑ c : Fin 8, h (t (i,c))) :
    E.risk p ≤ 64 * ((Fintype.card I : ℝ) * ∑ x, (∏ j, χ.mass (x j)) * E.K x * h x) := by
  let F (A : I → M) (t : I × Fin 8 → (Fin N → X)) (i : I) (c : Fin 8) :=
    E.choose A (E.columns A t) i * h (t (i,c))
  have hev : ∑ x, (∏ j, χ.mass (x j)) * E.K x * h x =
      (uniform I).avg fun i => (uniform (Fin 8)).avg fun c =>
        ((uniform M).iid I).avg fun A => (E.χ.iid (I × Fin 8)).avg fun t => F A t i c := by
    refine Eq.trans ?_ (E.weighted_identity h)
    rw [hχ]
    rfl
  rw [hev]
  calc
    _ ≤ ((uniform M).iid I).avg fun A => (E.χ.iid (I × Fin 8)).avg fun t =>
           8 * ∑ i, ∑ c, F A t i c := by
       apply avg_mono
       intro A
       apply avg_mono
       intro t
       rw [Finset.mul_sum]
       apply Finset.sum_le_sum
       intro i _
       apply le_trans (mul_le_mul_of_nonneg_left (hp t i) (E.choose_nonneg _ _ _))
       unfold F
       rw [← Finset.mul_sum, mul_left_comm]
    _ = _ := by
       simp only [← mul_avg, avg_sum]
       rw [sum_as_avg]
       simp_rw [sum_as_avg (ι := Fin 8)]
       rw [← mul_avg]
       norm_num
       ring

end Experiment
end GHS25.Selector.Shift
