import ShiftKernel

/-!
# Frodo scalar decoding via a real tilted convolution

The decoder gives two integer tails with different endpoints. Symmetry turns
both into upper tails. Undoing the tilt one coordinate at a time keeps the
exact overshoot, including the extra independent additive word.
-/

open Frodo.Algebraic

namespace GHS25.Selector.OneShift
open Shift Shift.Frodo Envelope
noncomputable section

section Tilt
variable {X : Type} [Fintype X] [AddCommGroup X] {χ : Law X} {v : X → ℤ}
  {z : ℝ} {m : ℕ}

/-- Reflect the fresh sample, not the fixed coefficient. In particular the
fixed column need not lie in the support of the law. -/
private theorem sum_natAbs (hs : ∀ y, χ.mass (-y) = χ.mass y)
    (ho : ∀ y, χ.mass y ≠ 0 → v (-y) = -v y) (c : ℤ) (f : ℤ → ℝ) :
    (∑ y, χ.mass y * f (c * v y)) = ∑ y, χ.mass y * f ((c.natAbs : ℤ) * v y) := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, ← Equiv.sum_comp (Equiv.neg X) (fun y => χ.mass y * f (c * v y))]
  apply Finset.sum_congr rfl
  intro y _
  change χ.mass (-y) * f (c * v (-y)) = _
  rw [hs]
  by_cases hy : χ.mass y = 0
  · simp [hy]
  rw [ho y hy, neg_mul, mul_neg]

/-- A single normalized step cancels its MGF and shifts the exponent of z.
`P` carries the product of the remaining normalizers. -/
private theorem tilt_step (hs : ∀ y, χ.mass (-y) = χ.mass y)
    (ho : ∀ y, χ.mass y ≠ 0 → v (-y) = -v y) (hz : 0 < z)
    (c d : ℤ) (P : ℝ) (f : ℤ → ℝ) :
    z ^ (-d) * (mgf χ v z c * P) * step χ v z c.natAbs f d =
      ∑ y, χ.mass y * (z ^ (-(d - c * v y)) * P * f (d - c * v y)) := by
  have hm : mgf χ v z c = mgf χ v z c.natAbs := sum_natAbs hs ho c (fun t => z ^ t)
  rw [hm, sum_natAbs hs ho c (fun t => z ^ (-(d - t)) * P * f (d - t)),
    step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [kernel, neg_sub, sub_eq_add_neg (_ * v y) d, zpow_add₀ hz.ne',
    div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff (mgf_pos χ v hz c.natAbs).ne']
  ring

private theorem tilt_row (hs : ∀ y, χ.mass (-y) = χ.mass y)
    (ho : ∀ y, χ.mass y ≠ 0 → v (-y) = -v y) (hz : 0 < z)
    (g : ℤ → ℝ) (x : Fin m → X) (d : ℤ) :
    z ^ (-d) * (∏ i, weight χ v z (x i)) * run χ v z (mags v x) (fun t => z ^ t * g t) d =
      ∑ y : Fin m → X, (∏ i, χ.mass (y i)) * g (d - ∑ i, v (y i) * v (x i)) := by
  induction m generalizing d with
  | zero =>
    simp [mags, run, ← mul_assoc, inv_mul_cancel₀ (zpow_pos hz d).ne']
  | succ m ih =>
    have hm : mags v x = (v (x 0)).natAbs :: mags v (fun i : Fin m => x i.succ) :=
      List.ofFn_succ
    rw [hm, run, Fin.prod_univ_succ, weight, tilt_step hs ho hz,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => X)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [ih (fun i => x i.succ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ys _
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_comm (v y) (v (x 0)), sub_add_eq_sub_sub, mul_assoc]

/-- Exact sum of the upper tails at `a` and `a + 1`. The leading step of
magnitude one samples the additive word, independently of the row. -/
theorem two_tail_eq (hs : ∀ y, χ.mass (-y) = χ.mass y)
    (ho : ∀ y, χ.mass y ≠ 0 → v (-y) = -v y) (hz : 0 < z) (x : Fin m → X) (a : ℤ) :
    tail (mass χ.mass) (Envelope.residual v x) a +
      tail (mass χ.mass) (Envelope.residual v x) (a + 1) =
    z ^ (-a) * mgf χ v z 1 * (∏ i, weight χ v z (x i)) *
      run χ v z (1 :: mags v x) (overshoot z) a := by
  let g (d : ℤ) : ℝ := (if d ≤ 0 then 1 else 0) + (if d < 0 then 1 else 0)
  calc
    _ = ∑ b, χ.mass b * ∑ y : Fin m → X, (∏ i, χ.mass (y i)) *
          g (a - v b - ∑ i, v (y i) * v (x i)) := by
      unfold tail
      rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← mul_assoc, mul_comm (χ.mass b)]
      simp only [mass, Envelope.residual, g, sub_sub, sub_nonpos, sub_neg,
        Int.add_one_le_iff, mul_add, mul_ite, mul_one, mul_zero]
    _ = _ := by
      simp_rw [← tilt_row hs ho hz g x]
      have hg : (fun t => z ^ t * g t) = overshoot z := rfl
      rw [hg, mul_assoc (z ^ (-a)) (mgf χ v z 1), run]
      simpa only [Int.natAbs_one, one_mul] using
        (tilt_step hs ho hz 1 a (∏ i, weight χ v z (x i))
          (run χ v z (mags v x) (overshoot z))).symm

end Tilt

variable {D B n : ℕ} {z : ℝ}

/-- The modular decoding failure is bounded by the two integer tails, with
no assumption on the fixed column `x`. -/
theorem cellRate_le_tilted (hBD : B < D) (χ : Law (Residue D)) (v : Residue D → ℤ)
    (hv : ∀ y, (v y : Residue D) = y) (hs : ∀ y, χ.mass (-y) = χ.mass y)
    (ho : ∀ y, χ.mass y ≠ 0 → v (-y) = -v y) (hz : 1 < z)
    (x : Fin (n+n) → Residue D) :
    cellRate χ (decode D B) x ≤
      z ^ (-threshold D B) * mgf χ v z 1 * (∏ i, weight χ v z (x i)) *
        run χ v z (1 :: mags v x) (overshoot z) (threshold D B) := by
  have ht := cellRate_le hBD χ v hv x
  rw [Envelope.symmetric hs ho] at ht
  exact ht.trans_eq (two_tail_eq hs ho (zero_lt_one.trans hz) x (threshold D B))

/-- The strict tail costs only `1 / z` since a negative integer is at most
`-1`. Averaging preserves the resulting uniform bound. -/
private theorem run_overshoot_le_chernoff {X : Type} [Fintype X] (χ : Law X) (v : X → ℤ)
    (hz : 1 < z) (xs : List ℕ) (d : ℤ) :
    run χ v z xs (overshoot z) d ≤ 1 + 1 / z := by
  have hz0 := zero_lt_one.trans hz
  induction xs generalizing d with
  | nil =>
    rw [run, overshoot, mul_add, mul_ite, mul_ite, mul_one, mul_zero]
    apply add_le_add
    · split
      · exact zpow_le_one_of_nonpos₀ hz.le ‹_›
      · exact zero_le_one
    · split
      · rw [one_div, ← zpow_neg_one]
        exact zpow_le_zpow_right₀ hz.le (by omega)
      · positivity
  | cons c xs ih =>
    rw [run, step]
    refine (Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (ih _) (kernel_nonneg χ v hz0 c y))).trans_eq ?_
    rw [← Finset.sum_mul, kernel_sum χ v hz0, one_mul]

/-- The plain Chernoff product bound, with the one-unit correction from
Frodo's half-open decoding interval. -/
theorem cellRate_le_chernoff (hBD : B < D) (χ : Law (Residue D)) (v : Residue D → ℤ)
    (hv : ∀ y, (v y : Residue D) = y) (hs : ∀ y, χ.mass (-y) = χ.mass y)
    (ho : ∀ y, χ.mass y ≠ 0 → v (-y) = -v y) (hz : 1 < z)
    (x : Fin (n+n) → Residue D) :
    cellRate χ (decode D B) x ≤
      (1 + 1 / z) * mgf χ v z 1 * z ^ (-threshold D B) * ∏ i, weight χ v z (x i) := by
  have hz0 := zero_lt_one.trans hz
  have hp : 0 ≤ z ^ (-threshold D B) * mgf χ v z 1 * (∏ i, weight χ v z (x i)) :=
    mul_nonneg (mul_nonneg (zpow_pos hz0 _).le (mgf_pos χ v hz0 _).le)
      (Finset.prod_nonneg fun i _ => (mgf_pos χ v hz0 (v (x i))).le)
  refine (cellRate_le_tilted hBD χ v hv hs ho hz x).trans ?_
  exact (mul_le_mul_of_nonneg_left (run_overshoot_le_chernoff χ v hz _ _) hp).trans_eq
    (by ring)

end
end GHS25.Selector.OneShift
