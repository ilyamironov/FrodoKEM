import FO.Base

/-!
# Finite averages and resampling the challenge

All averages here use counting measure normalized to total mass one.
In particular, the oracle averages range over *whole* functions.
-/
noncomputable section
open scoped BigOperators Classical
namespace FO

section
variable {I J : Type} [Fintype I] [Fintype J]

lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma avg_add (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

lemma avg_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have h : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c h

lemma avg_abs_sub_le (f g : I → ℝ) :
    |avg f - avg g| ≤ avg (fun i => |f i - g i|) := by
  unfold avg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma avg_sqrt_le [Nonempty I] (f : I → ℝ) (h : ∀ i, 0 ≤ f i) :
    avg (fun i => Real.sqrt (f i)) ≤ Real.sqrt (avg f) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ))
    (fun i => Real.sqrt (f i))
  simp only [one_mul, one_pow, Real.sq_sqrt (h _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hcs
  have hc : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  apply Real.le_sqrt_of_sq_le
  unfold avg
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  exact hcs.trans_eq (by field_simp)

lemma avg_prod (f : I × J → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev, mul_assoc]

lemma avg_comm (f : I → J → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

lemma avg_perm (e : Equiv.Perm I) (f : I → ℝ) : avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f]

lemma frac_eq (p : I → Prop) [DecidablePred p] : frac p = avg (fun i => if p i then 1 else 0) := by
  unfold frac
  congr 1
  funext i
  split <;> simp_all

end

variable {M R C : Type} [Fintype M] [Fintype R] [Nonempty R] [DecidableEq M]

/-- Exchanging a coordinate of a random function with an independent uniform coin
is an involution. Thus the coordinate of a uniform table is uniform. -/
lemma avg_eval (m : M) (f : R → ℝ) : avg (fun g : M → R => f (g m)) = avg f := by
  let swap : ((M → R) × R) → ((M → R) × R) := fun z => (Function.update z.1 m z.2, z.1 m)
  have hinv : Function.Involutive swap := by
    rintro ⟨t,r⟩
    simp [swap, Function.update_idem]
  have hh := avg_perm (Function.Involutive.toPerm swap hinv) (fun z => f z.2)
  rw [avg_prod, avg_prod] at hh
  change avg (fun g : M → R => avg (fun _ : R => f (g m))) =
    avg (fun _ : M → R => avg f) at hh
  simpa only [avg_const] using hh

/-- Keep the challenge coordinate of an external oracle, resampling all other
entries independently. Any statistic of the resulting function keeps its law. -/
lemma split_avg (m : M) (f : (M → R) → ℝ) :
    avg (fun g : M → R => avg (fun t : M → R => f (Function.update t m (g m)))) = avg f := by
  let swap : ((M → R) × (M → R)) → ((M → R) × (M → R)) :=
    fun z => (Function.update z.1 m (z.2 m), Function.update z.2 m (z.1 m))
  have hinv : Function.Involutive swap := by
    rintro ⟨g,t⟩
    simp [swap, Function.update_idem]
  have hh := avg_perm (Function.Involutive.toPerm swap hinv) (fun z => f z.2)
  rw [avg_prod, avg_prod] at hh
  change avg (fun g : M → R => avg (fun t => f (Function.update t m (g m)))) =
    avg (fun _ : M → R => avg f) at hh
  rwa [avg_const] at hh

/-- A second preimage of the challenge ciphertext under the external table. -/
def coll (E : M → R → C) (g : M → R) (m : M) : Prop :=
  ∃ x, x ≠ m ∧ E x (g x) = E m (g m)

omit [Fintype R] [Nonempty R] in
/-- A collision at a correctly decrypting message can be charged to another
message which fails. Each failing message gets at most one such charge, since
the decryption map is single valued. -/
lemma collision_fixed (E : M → R → C) (D : C → Option M) (g : M → R) :
    frac (coll E g) ≤ 2 * frac (fun m => D (E m (g m)) ≠ some m) := by
  let dec (x : M) := D (E x (g x))
  let fail (x : M) : ℝ := if dec x ≠ some x then 1 else 0
  let charge (m x : M) : ℝ := if dec x = some m then fail x else 0
  have hf (x : M) : 0 ≤ fail x := by unfold fail; split <;> norm_num
  have hc (m x : M) : 0 ≤ charge m x := by
    unfold charge
    split
    · apply hf
    · exact le_rfl
  have hcol (m : M) : (if coll E g m then (1 : ℝ) else 0) ≤ fail m + ∑ x, charge m x := by
    have hnn : 0 ≤ ∑ x, charge m x := Finset.sum_nonneg fun x _ => hc m x
    split
    next he =>
      by_cases hm : dec m = some m
      · obtain ⟨x, hxm, he⟩ := he
        have hx : dec x = some m := by unfold dec at *; rwa [he]
        have cx : charge m x = 1 := by simp [charge, fail, hx, Ne.symm hxm]
        calc
          (1 : ℝ) = charge m x := cx.symm
          _ ≤ ∑ y, charge m y := Finset.single_le_sum (fun y _ => hc m y) (Finset.mem_univ x)
          _ ≤ _ := le_add_of_nonneg_left (hf m)
      · have : fail m = 1 := ite_eq_left hm
        rw [this]
        exact le_add_of_nonneg_right hnn
    next => exact add_nonneg (hf m) hnn
  have hsingle (x : M) : (∑ m, charge m x) ≤ fail x := by
    cases hx : dec x with
    | none => simpa [charge, hx] using hf x
    | some y => simp [charge, hx]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hcol m)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := charge)] at hsum
  have hsum' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hsingle x)
  rw [frac_eq, frac_eq (fun m => D (E m (g m)) ≠ some m)]
  change avg (fun m => if coll E g m then (1 : ℝ) else 0) ≤ 2 * avg fail
  unfold avg
  rw [← mul_div_assoc, two_mul]
  exact div_le_div_of_nonneg_right (hsum.trans (add_le_add le_rfl hsum')) (Nat.cast_nonneg _)

lemma collision_bound [Nonempty M] (E : M → R → C) (D : C → Option M) {δ : ℝ}
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ) :
    avg (fun g => frac (coll E g)) ≤ 2 * δ := by
  let F (x : M) (r : R) : ℝ := if D (E x r) ≠ some x then 1 else 0
  calc
    _ ≤ avg (fun g : M → R => 2 * avg (fun x => F x (g x))) :=
      avg_mono fun g => by
        have hc := collision_fixed E D g
        rw [frac_eq (fun m => D (E m (g m)) ≠ some m)] at hc
        exact hc
    _ = 2 * avg (fun x => avg (fun g : M → R => F x (g x))) := by
      rw [avg_mul, avg_comm (fun (g : M → R) x => F x (g x))]
    _ ≤ 2 * avg (fun _ : M => δ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply avg_mono
      intro x
      rw [avg_eval x (F x)]
      have hx := h x
      rw [frac_eq] at hx
      exact hx
    _ = _ := by rw [avg_const]
end FO
