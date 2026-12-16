import FO.Tree
import FO.TreeNorm

/-!
# Two-sector estimates with feedback from projective measurements

At each node, the two branch vectors may have different squared norms.
The error estimate for the remaining subtree keeps the mean squared norm,
the mean bad-sector weight and the distance of the good components. Since
the bound adds over disjoint branches, query cost is the maximum path cost.
-/

noncomputable section
open scoped Classical
namespace FO

variable {I T W : Type} [Fintype I] {p : I → Prop} {b : ℝ}

/-- Remaining error for budget n, mean weight M, mean bad weight P,
and good-component distance G. -/
private def price (n : ℕ) (b M P G : ℝ) : ℝ :=
  G * Real.sqrt M + P + 4 * n * b * Real.sqrt M * Real.sqrt P +
    (2 * (n:ℝ)^2 - n) * b^2 * M

private lemma price_base (n : ℕ) {M P G : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) :
    G * Real.sqrt M + P ≤ price n b M P G := by
  unfold price
  have hn : 0 ≤ 2 * (n:ℝ)^2 - n := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.cast_succ]; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hn (sq_nonneg _)) hM))

private lemma price_step (n : ℕ) {M P P' G G' : ℝ}
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hP : 0 ≤ P) (hP' : 0 ≤ P')
    (hp : Real.sqrt P' ≤ Real.sqrt P + b * Real.sqrt M)
    (hg : G' ≤ G + 2 * b * Real.sqrt P) :
    price n b M P' G' ≤ price (n+1) b M P G := by
  have hp2 := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hp)).mpr hp
  rw [Real.sq_sqrt hP'] at hp2
  unfold price
  have head := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg M)) hp2)
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * (n:ℝ) * b * Real.sqrt M))
  refine (add_le_add_left head _).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by
      linear_combination (Real.sq_sqrt hP) + ((4*(n:ℝ)+1)*b^2) * (Real.sq_sqrt hM))

private lemma price_split (n : ℕ) {M M' P P' G G' : ℝ} (hb : 0 ≤ b)
    (hm : 0 ≤ M) (hm' : 0 ≤ M') (hp : 0 ≤ P) (hp' : 0 ≤ P')
    (hg : 0 ≤ G) (hg' : 0 ≤ G') :
    price n b M P (Real.sqrt G) + price n b M' P' (Real.sqrt G') ≤
    price n b (M + M') (P + P') (Real.sqrt (G + G')) := by
  have h1 := sqrt_cs hg hm hg' hm'
  have h2 := mul_le_mul_of_nonneg_left (sqrt_cs hm hp hm' hp')
    (by positivity : 0 ≤ 4 * (n:ℝ) * b)
  unfold price
  linarith only [h1,h2]

private lemma pair_cs (x y u v : Vec I) :
    mag x * mag u + mag y * mag v ≤
      2 * Real.sqrt (meanMass x y) * Real.sqrt (meanMass u v) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (meanMass_nonneg _ _), Real.sq_sqrt (meanMass_nonneg _ _)]
  unfold meanMass
  rw [← mag_sq x, ← mag_sq y, ← mag_sq u, ← mag_sq v]
  nlinarith only [sq_nonneg (mag x * mag v - mag y * mag u)]

private lemma pair_sum (x y : Vec I) :
    mag x + mag y ≤ 2 * Real.sqrt (meanMass x y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (meanMass_nonneg _ _)]
  unfold meanMass
  rw [← mag_sq x, ← mag_sq y]
  nlinarith only [sq_nonneg (mag x - mag y)]

private lemma bad_step {A : Vec I → Vec I} (hA : Iso A)
    (hc : ∀ u, mag (cut p (A u) - A (cut p u)) ≤ b * mag u) (x : Vec I) :
    mass (cut p (A x)) ≤ mass (cut p x) +
      2 * b * (mag (cut p x) * mag x) + b^2 * mass x := by
  have h := mag_add_le (cut p (A x) - A (cut p x)) (A (cut p x))
  rw [sub_add_cancel, hA.mag_eq] at h
  have ht := h.trans (add_le_add_left (hc x) _)
  rw [← mag_sq, ← mag_sq (cut p x), ← mag_sq x]
  exact ((sq_le_sq₀ (mag_nonneg _) ((mag_nonneg _).trans ht)).mpr ht).trans
    (le_of_eq (by ring))

private lemma bad_growth {A : Vec I → Vec I} (hA : Iso A)
    (hc : ∀ u, mag (cut p (A u) - A (cut p u)) ≤ b * mag u) (hb : 0 ≤ b) (x y : Vec I) :
    Real.sqrt (meanMass (cut p (A x)) (cut p (A y))) ≤
      Real.sqrt (meanMass (cut p x) (cut p y)) + b * Real.sqrt (meanMass x y) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have cs := mul_le_mul_of_nonneg_left (pair_cs (cut p x) (cut p y) x y) hb
  rw [add_sq, mul_pow, Real.sq_sqrt (meanMass_nonneg _ _), Real.sq_sqrt (meanMass_nonneg _ _)]
  have hx := bad_step hA hc x
  have hy := bad_step hA hc y
  unfold meanMass at *
  linarith only [hx,hy,cs]

private def sectorPrice (n : ℕ) (p : I → Prop) (b : ℝ) (x y : Vec I) : ℝ :=
  price n b (meanMass x y) (meanMass (cut p x) (cut p y)) (mag (cut (fun i => ¬p i) (x-y)))

private lemma sector_ask (n : ℕ) (t : Step p b) (ht : t.query = true) (hb : 0 ≤ b)
    (x y : Vec I) : sectorPrice n p b (t.L x) (t.R y) ≤ sectorPrice (n+1) p b x y := by
  obtain ⟨h,hc⟩ := t.ask ht
  have hm : meanMass (t.L x) (t.R y) = meanMass x y := by
    rw [meanMass, t.left.2, t.right.2, meanMass]
  unfold sectorPrice
  rw [hm, ← h]
  apply price_step n hb (meanMass_nonneg _ _) (meanMass_nonneg _ _) (meanMass_nonneg _ _)
    (bad_growth t.left hc hb x y)
  rw [← t.left.1]
  refine (to_good t.left hc (x-y)).trans (add_le_add_right ?_ _)
  rw [sector_cut_sub, mul_comm 2 b, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sector_mag_sub _ _).trans (pair_sum _ _)) hb

private lemma sector_idle (n : ℕ) (t : Step p b) (ht : t.query = false) (x y : Vec I) :
    sectorPrice n p b (t.L x) (t.R y) = sectorPrice n p b x y := by
  obtain ⟨hl, hr, he⟩ := t.idle ht
  let q := fun i => ¬p i
  have hcomm (z : Vec I) : cut q (t.R z) = t.R (cut q z) := by
    dsimp [q]
    rw [sector_cut_compl, hr, sector_cut_compl, t.right.1]
  unfold sectorPrice meanMass
  rw [t.left.2, t.right.2, hl, hr, t.left.2, t.right.2, sector_cut_sub, he x, hcomm x, hcomm y,
    ← t.right.1, t.right.mag_eq, ← sector_cut_sub]

omit [Fintype I] in
private lemma cut_swap (p q : I → Prop) (x : Vec I) : cut p (cut q x) = cut q (cut p x) := by
  funext i
  by_cases hi : p i <;> by_cases hj : q i <;> simp [cut,hi,hj]

private lemma sector_branch (n : ℕ) (p r : I → Prop) (hb : 0 ≤ b) (x y : Vec I) :
    sectorPrice n p b (cut r x) (cut r y) +
    sectorPrice n p b (cut (fun i => ¬r i) x) (cut (fun i => ¬r i) y) ≤
    sectorPrice n p b x y := by
  let q := fun i => ¬p i
  have h := price_split n hb
    (meanMass_nonneg (cut r x) (cut r y))
    (meanMass_nonneg (cut (fun i => ¬r i) x) (cut (fun i => ¬r i) y))
    (meanMass_nonneg (cut r (cut p x)) (cut r (cut p y)))
    (meanMass_nonneg (cut (fun i => ¬r i) (cut p x)) (cut (fun i => ¬r i) (cut p y)))
    (mass_nonneg (cut r (cut q (x-y)))) (mass_nonneg (cut (fun i => ¬r i) (cut q (x-y))))
  rw [meanMass_split, meanMass_split, mass_split] at h
  unfold sectorPrice
  rw [← sector_cut_sub, ← sector_cut_sub (fun i => ¬r i),
    cut_swap p r x, cut_swap p r y, cut_swap p (fun i => ¬r i) x,
    cut_swap p (fun i => ¬r i) y, cut_swap q r (x-y), cut_swap q (fun i => ¬r i) (x-y)]
  exact h

/-- The centered estimate is homogeneous of degree two in the two
unnormalized inputs. This lets the induction use the true weight of each
branch, even if the left and right experiments reach it with different
probabilities. -/
private lemma tree_invariant (s : Tree T W) (F : T → Step p b)
    (obs : I → W) (win : W → Prop) (hb : 0 ≤ b)
    (n : ℕ) (hn : s.cost (fun t => (F t).query) ≤ n) (x y : Vec I) :
    |(s.eval (fun t => (F t).L) obs win x - mass x / 2) -
     (s.eval (fun t => (F t).R) obs win y - mass y / 2)| ≤ sectorPrice n p b x y := by
  induction s generalizing n x y with
  | stop =>
    exact (terminal_sector p (win ∘ obs) x y).trans (price_base n hb (meanMass_nonneg _ _))
  | step t s ih =>
    rw [Tree.eval, Tree.eval, ← (F t).left.2 x, ← (F t).right.2 y]
    cases ht : (F t).query with
    | false =>
      simp only [Tree.cost, ht, Bool.false_eq_true, ↓reduceIte, zero_add] at hn
      exact (ih n hn _ _).trans_eq (sector_idle n (F t) ht x y)
    | true =>
      simp only [Tree.cost, ht, ↓reduceIte] at hn
      cases n with
      | zero => omega
      | succ n =>
        have h : s.cost (fun t => (F t).query) ≤ n := by omega
        exact (ih n h _ _).trans (sector_ask n (F t) ht hb x y)
  | branch a l r ihl ihr =>
    let c := a ∘ obs
    let e := fun i => ¬c i
    rw [Tree.cost, Nat.max_le] at hn
    have hl := ihl n hn.1 (cut c x) (cut c y)
    have hr := ihr n hn.2 (cut e x) (cut e y)
    refine le_trans ?_ (sector_branch n p c hb x y)
    refine le_trans ?_ (add_le_add hl hr)
    refine le_trans ?_ (abs_add_le _ _)
    rw [Tree.eval, Tree.eval, ← mass_split c x, ← mass_split c y]
    exact le_of_eq (congrArg abs (by simp only [e,c,Function.comp_def]; ring))

/-- The query budget uses worst-case path counts. A measurement does not
increase the error, even when the child trees have distinct query schedules. -/
theorem tree_sector (s : Tree T W) (F : T → Step p b) (obs : I → W) (win : W → Prop)
    (u : Vec I) (hu : mass u = 1) (hp : cut p u = 0) (hb : 0 ≤ b) :
    |s.eval (fun t => (F t).L) obs win u - s.eval (fun t => (F t).R) obs win u| ≤
      (2 * (s.cost (fun t => (F t).query) : ℝ)^2 - s.cost (fun t => (F t).query)) * b^2 := by
  have h := tree_invariant s F obs win hb _ le_rfl u u
  have h0 : cut (fun i => ¬ p i) (0 : Vec I) = 0 := by funext i; simp [cut]
  have m1 : meanMass u u = 1 := by unfold meanMass; rw [hu]; norm_num
  have m0 : meanMass (cut p u) (cut p u) = 0 := by simp [meanMass,hp,mass]
  simpa only [sub_sub_sub_cancel_right, sectorPrice, price, sub_self, h0, mag_zero, m1, m0,
    Real.sqrt_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one] using h
end FO
