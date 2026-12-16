import FO.Norm

/-!
# Observable comparison through two database sectors

Only a query shared by both evolutions can mix the good sector and its
complement. The interleaved operations may be arbitrary on the bad sector.
The estimate is for the difference of measurement probabilities.
-/

noncomputable section
open scoped Classical BigOperators
namespace FO

variable {I : Type} [Fintype I]

/-- A pair of steps. The commutator estimate in `ask` controls transfers in
both directions. In particular an `idle` step may perform a decapsulation. -/
structure Step (p : I → Prop) (b : ℝ) where
  L : Vec I → Vec I
  R : Vec I → Vec I
  left : Iso L
  right : Iso R
  query : Bool
  ask : query = true → L = R ∧ ∀ u, mag (cut p (L u) - L (cut p u)) ≤ b * mag u
  idle : query = false →
    (∀ u, cut p (L u) = L (cut p u)) ∧
    (∀ u, cut p (R u) = R (cut p u)) ∧
    ∀ u, cut (fun i => ¬p i) (L u) = cut (fun i => ¬p i) (R u)

private def centered (win : I → Prop) (u : Vec I) : ℝ :=
  2 * mass (cut win u) - mass u

private lemma sector_mass_cut_le (p : I → Prop) (u : Vec I) : mass (cut p u) ≤ mass u := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : p i
  · simp [cut, h]
  · simpa [cut, h] using sq_nonneg (u i)

private lemma centered_abs (win : I → Prop) (u : Vec I) : |centered win u| ≤ mass u := by
  have hm : 0 ≤ mass (cut win u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := sector_mass_cut_le win u
  unfold centered
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Center the classical output bit on {-1,+1} and use Cauchy-Schwarz on
the difference and the signed sum. The vectors may be subnormalized. -/
private lemma centered_diff {u v : Vec I} (hu : mass u ≤ 1) (hv : mass v ≤ 1)
    (win : I → Prop) :
    |centered win u - centered win v| ≤ 2 * mag (u - v) := by
  let g : Vec I := fun i => if win i then u i + v i else -(u i + v i)
  have hg : mass g ≤ 4 := by
    calc
      mass g ≤ 2 * mass u + 2 * mass v := by
        unfold mass
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp [g]
        split <;> nlinarith [sq_nonneg (u i - v i)]
      _ ≤ 4 := by linarith
  have hsum : centered win u - centered win v = ∑ i, (u - v) i * g i := by
    unfold centered mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : win i <;> simp [cut, g, h] <;> ring
  have hm : 0 ≤ mass (u-v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum]
  apply le_of_sq_le_sq _ (by unfold mag; positivity)
  rw [sq_abs, mul_pow, mag, Real.sq_sqrt hm]
  calc
    _ ≤ mass (u - v) * mass g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u-v) g
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hg hm]

lemma win_diff {u v : Vec I} (hu : mass u = 1) (hv : mass v = 1) (win : I → Prop) :
    |mass (cut win u) - mass (cut win v)| ≤ mag (u - v) := by
  have h := centered_diff hu.le hv.le win
  unfold centered at h
  rw [hu, hv, show 2 * mass (cut win u) - 1 - (2 * mass (cut win v) - 1) =
      2 * (mass (cut win u) - mass (cut win v)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma centered_split (p win : I → Prop) (u : Vec I) :
    centered win u = centered win (cut p u) + centered win (cut (fun i => ¬p i) u) := by
  unfold centered mass
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i <;> by_cases g : win i <;> simp [cut, h, g]

private lemma split_diff {u v : Vec I} (hu : mass u = 1) (hv : mass v = 1)
    (p win : I → Prop) :
    |mass (cut win u) - mass (cut win v)| ≤
      mag (cut (fun i => ¬p i) (u - v)) + (mass (cut p u) + mass (cut p v)) / 2 := by
  let q := fun i => ¬p i
  have huu := (sector_mass_cut_le q u).trans hu.le
  have hvv := (sector_mass_cut_le q v).trans hv.le
  have h := centered_diff huu hvv win
  have hcut : cut q u - cut q v = cut q (u-v) := by
    funext i
    by_cases hi : q i <;> simp [cut, hi]
  rw [hcut] at h
  have hbad := (abs_sub _ _).trans (add_le_add (centered_abs win (cut p u))
    (centered_abs win (cut p v)))
  have hsum : |centered win u - centered win v| ≤
      mass (cut p u) + mass (cut p v) + 2 * mag (cut q (u-v)) := by
    rw [centered_split p win u, centered_split p win v, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hbad h)
  unfold centered at hsum
  rw [hu, hv, show 2 * mass (cut win u) - 1 - (2 * mass (cut win v) - 1) =
      2 * (mass (cut win u) - mass (cut win v)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  change _ ≤ mag (cut q (u-v)) + _
  linarith

variable {p : I → Prop} {b : ℝ}

omit [Fintype I] in
lemma sector_cut_sub (p : I → Prop) (u v : Vec I) :
    cut p (u - v) = cut p u - cut p v := by
  funext i
  by_cases h : p i <;> simp [cut, h]

omit [Fintype I] in
lemma sector_cut_compl (p : I → Prop) (u : Vec I) :
    cut (fun i => ¬ p i) u = u - cut p u := by
  funext i
  by_cases h : p i <;> simp [cut, h]

omit [Fintype I] in
private lemma sector_cut_idem (p : I → Prop) (u : Vec I) :
    cut p (cut p u) = cut p u := by
  funext i
  by_cases h : p i <;> simp [cut, h]

lemma sector_mag_sub (u v : Vec I) : mag (u - v) ≤ mag u + mag v := by
  have h := mag_add_le u ((0 : Vec I) - v)
  rwa [mag_sub_comm 0 v, sub_zero, zero_sub, ← sub_eq_add_neg] at h

private lemma to_bad {A : Vec I → Vec I} (hA : Iso A)
    (hc : ∀ u, mag (cut p (A u) - A (cut p u)) ≤ b * mag u)
    (u : Vec I) (hu : mass u = 1) :
    mag (cut p (A u)) ≤ mag (cut p u) + b := by
  have h := mag_add_le (cut p (A u) - A (cut p u)) (A (cut p u))
  rw [sub_add_cancel, hA.mag_eq] at h
  have e := hc u
  have hmu : mag u = 1 := by simp [mag, hu]
  rw [hmu, mul_one] at e
  linarith

lemma to_good {A : Vec I → Vec I} (hA : Iso A)
    (hc : ∀ u, mag (cut p (A u) - A (cut p u)) ≤ b * mag u)
    (z : Vec I) :
    mag (cut (fun i => ¬p i) (A z)) ≤ mag (cut (fun i => ¬p i) z) + b * mag (cut p z) := by
  let q := fun i => ¬p i
  have h := hc (cut p z)
  rw [sector_cut_idem, mag_sub_comm, ← sector_cut_compl] at h
  have e := mag_add_le (cut q (A z) - cut q (A (cut p z))) (cut q (A (cut p z)))
  rw [sub_add_cancel, ← sector_cut_sub, ← hA.1, ← sector_cut_compl] at e
  have he := mag_cut_le q (A (cut q z))
  rw [hA.mag_eq] at he
  exact e.trans (add_le_add he h)

private lemma invariant (s : List (Step p b)) (u : Vec I)
    (hu : mass u = 1) (hp : cut p u = 0) (hb : 0 ≤ b) :
    let x := s.foldl (fun x t => t.L x) u
    let y := s.foldl (fun x t => t.R x) u
    let n := (s.countP Step.query : ℝ)
    mass x = 1 ∧ mass y = 1 ∧ mag (cut p x) ≤ n * b ∧ mag (cut p y) ≤ n * b ∧
      mag (cut (fun i => ¬p i) (x - y)) ≤ n * (n-1) * b^2 := by
  induction s using List.reverseRecOn with
  | nil =>
    have h0 : cut (fun i => ¬p i) (0 : Vec I) = 0 := by funext i; simp [cut]
    simp [hu, hp, h0, mag_zero]
  | append_singleton s t ih =>
    let x := s.foldl (fun x t => t.L x) u
    let y := s.foldl (fun x t => t.R x) u
    let n := (s.countP Step.query : ℝ)
    let q := fun i => ¬ p i
    obtain ⟨hx, hy, hpx, hpy, hq⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_append,
      List.countP_singleton, Nat.cast_add]
    refine ⟨(t.left.2 x).trans hx, (t.right.2 y).trans hy, ?_⟩
    cases ht : t.query with
    | false =>
      obtain ⟨hl, hr, he⟩ := t.idle ht
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, hl, hr,
        t.left.mag_eq, t.right.mag_eq]
      refine ⟨hpx, hpy, ?_⟩
      have hcomm : ∀ z, cut q (t.R z) = t.R (cut q z) := by
        intro z
        dsimp [q]
        rw [sector_cut_compl, hr, sector_cut_compl, t.right.1]
      rw [sector_cut_sub, he x, hcomm x, hcomm y, ← t.right.1, t.right.mag_eq,
        ← sector_cut_sub]
      exact hq
    | true =>
      obtain ⟨he, hc⟩ := t.ask ht
      simp only [↓reduceIte, Nat.cast_one, ← he]
      refine ⟨(to_bad t.left hc x hx).trans ?_, (to_bad t.left hc y hy).trans ?_, ?_⟩
      · rw [add_mul, one_mul]
        exact add_le_add_left hpx _
      · rw [add_mul, one_mul]
        exact add_le_add_left hpy _
      · rw [← t.left.1]
        have hw : mag (cut p (x-y)) ≤ n * b + n * b := by
          rw [sector_cut_sub]
          exact (sector_mag_sub _ _).trans (add_le_add hpx hpy)
        refine (to_good t.left hc (x-y)).trans
          ((add_le_add hq (mul_le_mul_of_nonneg_left hw hb)).trans ?_)
        dsimp [n]
        exact le_of_eq (by ring)

/-- The two-sector bound. Only shared queries contribute to the error. -/
theorem sector_bound (s : List (Step p b)) (u : Vec I) (win : I → Prop)
    (hu : mass u = 1) (hp : cut p u = 0) (hb : 0 ≤ b) :
    |mass (cut win (s.foldl (fun x t => t.L x) u)) -
        mass (cut win (s.foldl (fun x t => t.R x) u))| ≤
      (2 * (s.countP Step.query : ℝ)^2 - (s.countP Step.query : ℝ)) * b^2 := by
  obtain ⟨hx, hy, hpx, hpy, hq⟩ := invariant s u hu hp hb
  have mx := sq_le_sq₀ (mag_nonneg _) (le_trans (mag_nonneg _) hpx) |>.mpr hpx
  have my := sq_le_sq₀ (mag_nonneg _) (le_trans (mag_nonneg _) hpy) |>.mpr hpy
  rw [mag_sq] at mx my
  refine (split_diff hx hy p win).trans ?_
  linarith only [hq, mx, my]

end FO
