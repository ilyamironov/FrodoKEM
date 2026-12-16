import FO.Tree
import FO.TreeNorm

/-!
# A hybrid bound for adaptive oracle schedules

A projective measurement splits both trajectories into unnormalized branches.
Centering by half the branch mass makes the terminal estimate independent of
which model assigned that branch the larger probability. Cauchy–Schwarz at
each join gives a bound in terms of maximum path cost.
-/
noncomputable section
open scoped Classical
namespace FO

variable {I T W : Type} [Fintype I]

private lemma active_distance (L R : Vec I → Vec I) (e : ℝ) (he : 0 ≤ e)
    (hl : Iso L) (hr : Iso R) (h : ∀ v, mag (L v - R v) ≤ e * mag v) (x y : Vec I) :
    mag (L x - R y) ≤ mag (x - y) + e * Real.sqrt (meanMass x y) := by
  rcases le_total (mass x) (mass y) with hxy | hyx
  · have hx : mag x ≤ Real.sqrt (meanMass x y) :=
      Real.sqrt_le_sqrt (by unfold meanMass; linarith)
    refine (mag_triangle (L x) (R x) (R y)).trans ?_
    rw [hr.dist, add_comm]
    exact add_le_add le_rfl ((h x).trans (mul_le_mul_of_nonneg_left hx he))
  · have hy : mag y ≤ Real.sqrt (meanMass x y) :=
      Real.sqrt_le_sqrt (by unfold meanMass; linarith)
    refine (mag_triangle (L x) (L y) (R y)).trans ?_
    rw [hl.dist]
    exact add_le_add le_rfl ((h y).trans (mul_le_mul_of_nonneg_left hy he))

private lemma active_charge (L R : Vec I → Vec I) (e : ℝ) (he : 0 ≤ e)
    (hl : Iso L) (hr : Iso R) (h : ∀ v, mag (L v - R v) ≤ e * mag v)
    (x y : Vec I) (j : ℕ) :
    mag (L x - R y) * Real.sqrt (meanMass x y) + (j:ℝ) * e * meanMass x y ≤
      mag (x - y) * Real.sqrt (meanMass x y) + ((1+j:ℕ):ℝ) * e * meanMass x y := by
  refine (add_le_add (mul_le_mul_of_nonneg_right (active_distance L R e he hl hr h x y)
    (Real.sqrt_nonneg _)) (le_refl _)).trans ?_
  rw [add_mul, mul_assoc e, ← sq, Real.sq_sqrt (meanMass_nonneg x y),
      Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by ring)

omit [Fintype I] in
private lemma cut_diff (p : I → Prop) (x y : Vec I) :
    cut p x - cut p y = cut p (x - y) := by
  funext i
  by_cases h : p i <;> simp [cut, h]

private lemma split_distance (p : I → Prop) (x y : Vec I) :
    mag (cut p x - cut p y) * Real.sqrt (meanMass (cut p x) (cut p y)) +
    mag (cut (fun i => ¬p i) x - cut (fun i => ¬p i) y) *
      Real.sqrt (meanMass (cut (fun i => ¬p i) x) (cut (fun i => ¬p i) y)) ≤
    mag (x-y) * Real.sqrt (meanMass x y) := by
  rw [cut_diff, cut_diff]
  refine (sqrt_cs (mass_nonneg _) (meanMass_nonneg _ _)
    (mass_nonneg _) (meanMass_nonneg _ _)).trans ?_
  rw [mass_split, meanMass_split]
  exact le_rfl

private lemma split_charge {e : ℝ} (he : 0 ≤ e) (j k : ℕ) (p : I → Prop) (x y : Vec I) :
    (j:ℝ) * e * meanMass (cut p x) (cut p y) +
    (k:ℝ) * e * meanMass (cut (fun i => ¬p i) x) (cut (fun i => ¬p i) y) ≤
    (max j k : ℕ) * e * meanMass x y := by
  rw [← meanMass_split p x y, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_max_left _ _)) he) (meanMass_nonneg _ _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_max_right _ _)) he) (meanMass_nonneg _ _))

private lemma centered_split (p : I → Prop) (x y : Vec I) (a b c d : ℝ) :
    |(a + b - mass x / 2) - (c + d - mass y / 2)| ≤
      |(a - mass (cut p x) / 2) - (c - mass (cut p y) / 2)| +
      |(b - mass (cut (fun i => ¬p i) x) / 2) -
       (d - mass (cut (fun i => ¬p i) y) / 2)| := by
  rw [← mass_split p x, ← mass_split p y]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  ring

private theorem tree_hybrid_centered (s : Tree T W) (L R : T → Vec I → Vec I)
    (active : T → Bool) (obs : I → W) (win : W → Prop) (x y : Vec I) (e : ℝ)
    (he0 : 0 ≤ e) (hL : ∀ t, Iso (L t)) (hR : ∀ t, Iso (R t))
    (he : ∀ t, active t = true → ∀ v, mag (L t v - R t v) ≤ e * mag v)
    (hi : ∀ t, active t = false → L t = R t) :
    |(s.eval L obs win x - mass x / 2) - (s.eval R obs win y - mass y / 2)| ≤
      mag (x-y) * Real.sqrt (meanMass x y) + (s.cost active : ℝ) * e * meanMass x y := by
  induction s generalizing x y with
  | stop =>
    simp only [Tree.eval, Tree.cost, Nat.cast_zero, zero_mul, add_zero]
    exact terminal_diff _ x y
  | step t s ih =>
    have h := ih (L t x) (R t y)
    have hm : meanMass (L t x) (R t y) = meanMass x y := by
      unfold meanMass
      rw [(hL t).2, (hR t).2]
    rw [(hL t).2, (hR t).2, hm] at h
    simp only [Tree.eval, Tree.cost]
    cases ht : active t with
    | false =>
      rw [hi t ht, (hR t).dist] at h
      simpa [hi t ht] using h
    | true => exact h.trans (active_charge _ _ e he0 (hL t) (hR t) (he t ht) x y _)
  | branch test a b ih₁ ih₂ =>
    let p := test ∘ obs
    simp only [Tree.eval, Tree.cost]
    refine (centered_split p x y _ _ _ _).trans ?_
    refine (add_le_add (ih₁ _ _) (ih₂ _ _)).trans ?_
    rw [add_add_add_comm]
    exact add_le_add (split_distance p x y) (split_charge he0 _ _ p x y)

theorem tree_hybrid (s : Tree T W) (L R : T → Vec I → Vec I) (active : T → Bool)
    (obs : I → W) (win : W → Prop) (u : Vec I) (e : ℝ) (hu : mass u = 1)
    (he0 : 0 ≤ e) (hL : ∀ t, Iso (L t)) (hR : ∀ t, Iso (R t))
    (he : ∀ t, active t = true → ∀ v, mag (L t v - R t v) ≤ e * mag v)
    (hi : ∀ t, active t = false → L t = R t) :
    |s.eval L obs win u - s.eval R obs win u| ≤ (s.cost active : ℝ) * e := by
  have h := tree_hybrid_centered s L R active obs win u u e he0 hL hR he hi
  have hm : meanMass u u = 1 := by unfold meanMass; rw [hu]; norm_num
  simpa only [sub_sub_sub_cancel_right, sub_self, mag_zero, zero_mul, zero_add,
    hm, mul_one] using h

end FO
