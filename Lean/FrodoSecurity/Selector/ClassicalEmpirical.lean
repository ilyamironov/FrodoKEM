import Selector.SeedPrefix

/-!
# Empirical error from a bounded number of classical reads

Fix the keys and the selector's auxiliary coins. Replacing an unread
encryption tape preserves the selector's output. At a read address the
output may change arbitrarily, but its score on the new tape is at most
the sum of all users' scores there. Count reads in the original run.
-/
namespace GHS25.Selector.ClassicalAccess
open scoped Classical
open Seed Finset
open Shift.Law (uniform)
noncomputable section

variable {U R V : Type} [Fintype U] [Fintype R] [Fintype V] [Nonempty V]

/-- The same resampling involution works for each possible address, even
when the set of inspected entries depends on the whole execution. -/
private theorem row_bound (a : (R → V) → U → ℝ) (valid : ∀ D, IsSelection (a D))
    (seen : (R → V) → Finset R)
    (stable : ∀ D D', (∀ r ∈ seen D, D r = D' r) → seen D = seen D' ∧ a D = a D')
    (x : U → V → ℝ) (hx : ∀ i t, 0 ≤ x i t) (p : U → ℝ)
    (hp : ∀ i, E (uniform V) (x i) = p i) (r : R) :
    E ((uniform V).iid R) (fun D => select (a D) (fun i => x i (D r))) ≤
      E ((uniform V).iid R) (fun D =>
        select (a D) p + if r ∈ seen D then ∑ i, p i else 0) := by
  let f := fun D : R → V => select (a D) (fun i => x i (D r))
  let ν := uniform V
  have eq : E (ν.iid R) f = E (ν.iid R)
      (fun D => E ν (fun v => f (Function.update D r v))) := by
    rw [← E_swap ν (ν.iid R) (fun v D => f (Function.update D r v))]
    exact (ν.resample r f).symm
  change E (ν.iid R) f ≤ _
  rw [eq]
  apply E_mono
  intro D
  by_cases h : r ∈ seen D
  · rw [ite_eq_left h]
    have pos : 0 ≤ select (a D) p := by
      apply sum_nonneg
      intro i _
      exact mul_nonneg ((valid D).nonneg i) ((hp i) ▸ E_nonneg _ (hx i))
    refine le_trans ?_ (le_add_of_nonneg_left pos)
    calc
      _ ≤ E ν (fun v => ∑ i, x i v) := by
        apply E_mono
        intro v
        simp only [f, Function.update_self]
        exact select_le (valid _) (sum_nonneg fun i _ => hx i v)
          (fun i => single_le_sum (f := fun j => x j v) (fun j _ => hx j v) (mem_univ i))
      _ = ∑ i, p i := by rw [E_sum]; exact sum_congr rfl fun i _ => hp i
  · have same (v : V) : a (Function.update D r v) = a D := by
      apply Eq.symm
      refine (stable _ _ ?_).2
      intro s hs
      exact (Function.update_of_ne (show s ≠ r from fun e => h (e ▸ hs)) _ _).symm
    rw [ite_eq_right h, add_zero]
    apply le_of_eq
    simp only [f, same, Function.update_self, select, E_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_comm (a D i), E_mul, ν, hp]

/-- A prefix with at most L distinct reads pays at most L times the sum
of the fresh user rates divided by the encryption-table size. -/
theorem reads_bound [Nonempty R] {L : ℕ} (a : (R → V) → U → ℝ)
    (valid : ∀ D, IsSelection (a D)) (seen : (R → V) → Finset R)
    (cap : ∀ D, (seen D).card ≤ L)
    (stable : ∀ D D', (∀ r ∈ seen D, D r = D' r) → seen D = seen D' ∧ a D = a D')
    (x : U → V → ℝ) (hx : ∀ i t, 0 ≤ x i t) (p : U → ℝ)
    (hp : ∀ i, E (uniform V) (x i) = p i) :
    E ((uniform V).iid R) (fun D => select (a D) (fun i => empirical (fun r => x i (D r)))) ≤
      E ((uniform V).iid R) (fun D => select (a D) p) + (L:ℝ) * (∑ i, p i) / Fintype.card R := by
  let μ := (uniform V).iid R
  have hR : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hp0 : 0 ≤ ∑ i, p i := by
    refine sum_nonneg fun i _ => ?_
    rw [← hp i]
    exact E_nonneg _ (hx i)
  have escore (D : R → V) :
      select (a D) (fun i => empirical (fun r => x i (D r))) =
      (∑ r, select (a D) (fun i => x i (D r))) * (1 / Fintype.card R : ℝ) := by
    simp only [select, empirical, div_eq_mul_inv, ← mul_assoc, one_mul, ← sum_mul, mul_sum]
    rw [sum_comm]
  have limit (D : R → V) :
      (∑ r, (select (a D) p + if r ∈ seen D then ∑ i, p i else 0)) ≤
      select (a D) p * (Fintype.card R : ℝ) + (L:ℝ) * (∑ i, p i) := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast cap D) hp0)
  simp only [escore, E_mul, E_sum]
  calc
    _ ≤ (∑ r, E μ (fun D =>
        select (a D) p + if r ∈ seen D then ∑ i, p i else 0)) * (1 / Fintype.card R : ℝ) :=
      mul_le_mul_of_nonneg_right
        (sum_le_sum fun r _ => row_bound a valid seen stable x hx p hp r) (by positivity)
    _ ≤ E μ (fun D => select (a D) p * (Fintype.card R : ℝ) +
        (L:ℝ) * (∑ i, p i)) * (1 / Fintype.card R : ℝ) := by
      rw [← E_sum]
      exact mul_le_mul_of_nonneg_right (E_mono μ limit) (by positivity)
    _ = _ := by
      rw [E_add, E_mul, E_const]
      unfold μ
      field_simp

end
end GHS25.Selector.ClassicalAccess
