import ShiftKernel

/-! The exceptional-column term in the one-shift bound. Count the exact set of
hits under the tilted product law, then use a union bound on the three counts. -/
namespace GHS25.Selector.OneShift
open Shift Finset
noncomputable section
variable {X : Type} [Fintype X]

/-- Strict binomial lower tail. Terms with `j > m` vanish by `Nat.choose`. -/
def binomialLT (m k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range k, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

/-- One particular set of successful coordinates. Factoring the probability
rather than taking odds keeps both deterministic cases `p = 0, 1`. -/
private theorem iid_hit_set (μ : Law X) (P : X → Prop) [DecidablePred P]
    {m : ℕ} (s : Finset (Fin m)) :
    (∑ x : Fin m → X, if univ.filter (fun i => P (x i)) = s then (μ.iid (Fin m)).mass x else 0) =
      (∑ a with P a, μ.mass a) ^ s.card * (1 - ∑ a with P a, μ.mass a) ^ (m - s.card) := by
  let p := ∑ a with P a, μ.mass a
  have miss : (∑ a with ¬P a, μ.mass a) = 1 - p := by
    rw [eq_sub_iff_add_eq', sum_filter_add_sum_filter_not, μ.total]
  have coord (i : Fin m) : (∑ a, if P a ↔ i ∈ s then μ.mass a else 0) =
      if i ∈ s then p else 1 - p := by
    by_cases hi : i ∈ s
    · simp [hi, p, sum_filter]
    · simp [hi, ← miss, sum_filter]
  calc
    _ = ∑ x : Fin m → X, ∏ i, if P (x i) ↔ i ∈ s then μ.mass (x i) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [Fintype.prod_ite_zero]
      simp [Finset.ext_iff, Law.iid]
    _ = ∏ i, if i ∈ s then p else 1 - p := by
      rw [← Fintype.prod_sum (fun i a => if P a ↔ i ∈ s then μ.mass a else 0)]
      exact prod_congr rfl fun i _ => coord i
    _ = _ := by
      rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
        prod_const, prod_const, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]

/-- Exact mass at `j`, including `j > m` where there are no such hit sets. -/
theorem iid_count_eq (μ : Law X) (v : X → ℤ) (m d j : ℕ) :
    (μ.iid (Fin m)).avg (fun x => if (mags v x).count d = j then 1 else 0) =
      (m.choose j : ℝ) * (∑ a with (v a).natAbs = d, μ.mass a) ^ j *
        (1 - ∑ a with (v a).natAbs = d, μ.mass a) ^ (m - j) := by
  let hits (x : Fin m → X) := univ.filter fun i => (v (x i)).natAbs = d
  let p := ∑ a with (v a).natAbs = d, μ.mass a
  calc
    _ = ∑ s ∈ powersetCard j (univ : Finset (Fin m)),
          ∑ x, if hits x = s then (μ.iid (Fin m)).mass x else 0 := by
      rw [sum_comm]
      simp [Law.avg, mags, List.count_ofFn, hits, sum_ite_eq, mem_powersetCard, mul_ite]
    _ = ∑ _s ∈ powersetCard j (univ : Finset (Fin m)), p ^ j * (1 - p) ^ (m - j) := by
      apply sum_congr rfl
      intro s hs
      rw [← (mem_powersetCard.mp hs).2]
      exact iid_hit_set μ (fun a => (v a).natAbs = d) s
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, ← mul_assoc]

/-- The probability of fewer than `k` hits, without a restriction on the cutoff. -/
theorem iid_count_lt (μ : Law X) (v : X → ℤ) (m d k : ℕ) :
    (μ.iid (Fin m)).avg (fun x => if (mags v x).count d < k then 1 else 0) =
      binomialLT m k (∑ a with (v a).natAbs = d, μ.mass a) := by
  unfold binomialLT
  simp_rw [← iid_count_eq μ v m d]
  unfold Law.avg
  rw [sum_comm (s := range k)]
  apply sum_congr rfl
  intro x _
  simp only [← mul_sum, sum_ite_eq, mem_range]

/-- Mass of magnitude `d` under the tilt of `χ` by `w`. -/
def tiltedHit (χ : Law X) (v : X → ℤ) (w : X → ℝ) (d : ℕ) : ℝ :=
  ∑ a with (v a).natAbs = d, χ.mass a * w a / χ.avg w

/-- Absorb the product of weights into the iid law, leaving the normalizing
factor outside the exact lower tail. -/
theorem weighted_count_lt (χ : Law X) (v : X → ℤ) (w : X → ℝ) (hw : ∀ a, 0 < w a)
    (m d k : ℕ) :
    (χ.iid (Fin m)).avg (fun x => (∏ i, w (x i)) *
      (if (mags v x).count d < k then 1 else 0)) =
      (χ.avg w) ^ m * binomialLT m k (tiltedHit χ v w d) := by
  have hM : 0 < χ.avg w := by
    obtain ⟨a, ha⟩ : ∃ a, 0 < χ.mass a := by
      by_contra! h
      exact one_pos.not_ge (χ.total.symm.trans_le (sum_nonpos fun i _ => h i))
    exact sum_pos' (fun i _ => mul_nonneg (χ.nonneg i) (hw i).le)
      ⟨a, mem_univ a, mul_pos ha (hw a)⟩
  let π : Law X := {
    mass := fun a => χ.mass a * w a / χ.avg w
    nonneg := fun a => div_nonneg (mul_nonneg (χ.nonneg a) (hw a).le) hM.le
    total := by rw [← sum_div]; exact div_self hM.ne' }
  have tilt (x : Fin m → X) :
      (χ.iid (Fin m)).mass x * (∏ i, w (x i)) = (χ.avg w) ^ m * (π.iid (Fin m)).mass x := by
    change (∏ i, χ.mass (x i)) * _ = _ * ∏ i, χ.mass (x i) * w (x i) / χ.avg w
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      mul_div_cancel₀ _ (pow_ne_zero m hM.ne'), prod_mul_distrib]
  change _ = (χ.avg w) ^ m * binomialLT m k (∑ a with (v a).natAbs = d, π.mass a)
  rw [← iid_count_lt π v m d k]
  simp only [Law.avg, mul_sum, ← mul_assoc, tilt]

/-- The excess above the good-column envelope is supported on a union of
three lower tails. Neither pointwise estimate is needed off the support. -/
theorem exceptional_column_bound (χ : Law X) (v : X → ℤ) (w : X → ℝ) (hw : ∀ a, 0 < w a)
    {m : ℕ} (k1 k2 k3 : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (r : (Fin m → X) → ℝ)
    (hgood : ∀ x, (∀ i, χ.mass (x i) ≠ 0) →
      k1 ≤ (mags v x).count 1 ∧ k2 ≤ (mags v x).count 2 ∧ k3 ≤ (mags v x).count 3 →
      r x ≤ c * ∏ i, w (x i))
    (hall : ∀ x, (∀ i, χ.mass (x i) ≠ 0) → r x ≤ 2 * t * ∏ i, w (x i)) :
    (χ.iid (Fin m)).avg (fun x => max (r x - c * ∏ i, w (x i)) 0) ≤
      2 * t * (χ.avg w) ^ m * (binomialLT m k1 (tiltedHit χ v w 1) +
        binomialLT m k2 (tiltedHit χ v w 2) + binomialLT m k3 (tiltedHit χ v w 3)) := by
  let W (x : Fin m → X) := ∏ i, w (x i)
  let bad (d k : ℕ) (x : Fin m → X) : ℝ := if (mags v x).count d < k then 1 else 0
  have cost (d k : ℕ) : (χ.iid (Fin m)).avg (fun x => 2 * t * W x * bad d k x) =
      2 * t * (χ.avg w) ^ m * binomialLT m k (tiltedHit χ v w d) := by
    rw [mul_assoc (2 * t), ← weighted_count_lt χ v w hw m d k]
    simp only [Law.avg, W, bad, mul_sum, mul_assoc, mul_left_comm]
  calc
    _ ≤ (χ.iid (Fin m)).avg (fun x => 2 * t * W x * (bad 1 k1 x + bad 2 k2 x + bad 3 k3 x)) := by
      apply sum_le_sum
      intro x _
      by_cases hx : (χ.iid (Fin m)).mass x = 0
      · simp [hx]
      change (∏ i, χ.mass (x i)) ≠ 0 at hx
      have hs (i : Fin m) : χ.mass (x i) ≠ 0 := prod_ne_zero_iff.mp hx i (mem_univ i)
      apply mul_le_mul_of_nonneg_left _ ((χ.iid (Fin m)).nonneg x)
      have hW : 0 ≤ W x := prod_nonneg fun i _ => (hw (x i)).le
      have hT : 0 ≤ 2 * t * W x := by positivity
      by_cases hg : k1 ≤ (mags v x).count 1 ∧ k2 ≤ (mags v x).count 2 ∧ k3 ≤ (mags v x).count 3
      · have hbad (d k : ℕ) : 0 ≤ bad d k x := by unfold bad; split <;> simp
        exact (max_le (sub_nonpos.mpr (hgood x hs hg)) le_rfl).trans
          (mul_nonneg hT (add_nonneg (add_nonneg (hbad _ _) (hbad _ _)) (hbad _ _)))
      · have hbad : 1 ≤ bad 1 k1 x + bad 2 k2 x + bad 3 k3 x := by
          unfold bad
          split_ifs <;> norm_num
          omega
        exact (max_le ((sub_le_self _ (mul_nonneg hc hW)).trans (hall x hs)) hT).trans
          (le_mul_of_one_le_right hT hbad)
    _ = _ := by
      rw [mul_add, mul_add, ← cost, ← cost, ← cost]
      simp only [Law.avg, mul_add, sum_add_distrib]

end
end GHS25.Selector.OneShift
