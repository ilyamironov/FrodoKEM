import ShiftKernel

/-!
# Soundness of the one-shift convolution certificate

`DP.Valid` checks a finite rectangle of fixed-point upper bounds, not the
vectors being bounded. The table need not be the least possible envelope.
`run_le_of_certificate` and `run_overshoot_le_two` are the public bounds.
-/
namespace GHS25.Selector.OneShift
open Shift
noncomputable section
variable {X : Type} [Fintype X]

/-! ## Exact operators and order of the factors -/

section Operators
variable (χ : Law X) (v : X → ℤ) {z : ℝ}

theorem step_mono (hz : 0 < z) (x : ℕ) {f g : ℤ → ℝ} (h : ∀ d, f d ≤ g d) (d : ℤ) :
    step χ v z x f d ≤ step χ v z x g d :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h _) (kernel_nonneg χ v hz x y)

theorem step_const (hz : 0 < z) (x : ℕ) (c : ℝ) (d : ℤ) :
    step χ v z x (fun _ => c) d = c := by
  rw [step, ← Finset.sum_mul, kernel_sum χ v hz, one_mul]

theorem step_zero (hz : 0 < z) (f : ℤ → ℝ) : step χ v z 0 f = f := by
  funext d
  simp only [step, Nat.cast_zero, zero_mul, sub_zero, ← Finset.sum_mul, kernel_sum χ v hz, one_mul]

theorem step_comm (z : ℝ) (x y : ℕ) (f : ℤ → ℝ) :
    step χ v z x (step χ v z y f) = step χ v z y (step χ v z x f) := by
  funext d
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [sub_right_comm, mul_left_comm]

theorem run_perm (z : ℝ) {xs ys : List ℕ} (p : xs.Perm ys) (f : ℤ → ℝ) :
    run χ v z xs f = run χ v z ys f := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [run, run, ih]
  | swap x y xs => exact step_comm χ v z y x _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem overshoot_le_left (hz : 0 < z) (d : ℤ) : overshoot z d ≤ 2 * z ^ d := by
  rw [overshoot, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (zpow_pos hz _).le
  split_ifs <;> norm_num

theorem overshoot_le_two (hz : 1 ≤ z) (d : ℤ) : overshoot z d ≤ 2 := by
  by_cases hd : d ≤ 0
  · exact (overshoot_le_left (zero_lt_one.trans_le hz) d).trans
      (mul_le_of_le_one_right (by norm_num) (zpow_le_one_of_nonpos₀ hz hd))
  · simp [overshoot, hd, mt Int.le_of_lt hd]

/-- No restriction on the number, sizes or multiplicities of the factors. -/
theorem run_overshoot_le_two (hz : 1 ≤ z) (xs : List ℕ) (d : ℤ) :
    run χ v z xs (overshoot z) d ≤ 2 := by
  have hz' := zero_lt_one.trans_le hz
  induction xs generalizing d with
  | nil => exact overshoot_le_two hz d
  | cons x xs ih => exact (step_mono χ v hz' x ih d).trans_eq (step_const χ v hz' x 2 d)

end Operators

namespace DP

/-- Row index, including the extra factor for the independent noise. -/
def cost : List ℕ → ℕ
  | [] => 0
  | x :: xs => cost xs + x * x

private def blocks (k1 k2 k3 : ℕ) : List ℕ :=
  List.replicate k3 3 ++ List.replicate k2 2 ++ List.replicate k1 1

/-- `run` evaluates the innermost (rightmost) factors first: ones, twos, threes. -/
def seed (k1 k2 k3 : ℕ) : List ℕ := blocks k1 k2 k3 ++ [1]

theorem cost_append (xs ys : List ℕ) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih => simp only [List.cons_append, cost, ih]; omega

theorem cost_replicate (k x : ℕ) : cost (List.replicate k x) = k * (x * x) := by
  induction k with
  | zero => simp [cost]
  | succ k ih => rw [List.replicate_succ, cost, ih, Nat.succ_mul]

theorem cost_seed (k1 k2 k3 : ℕ) : cost (seed k1 k2 k3) = 1 + k1 + 4*k2 + 9*k3 := by
  simp only [seed, blocks, cost_append, cost_replicate, cost]
  ring

/-- Split off exactly the required multiset. The remainder comes from `xs`,
not from the additional slot, and may still contain zeros. -/
theorem perm_seed {xs : List ℕ} {b k1 k2 k3 : ℕ} (hb : ∀ x ∈ xs, x ≤ b)
    (h1 : k1 ≤ xs.count 1) (h2 : k2 ≤ xs.count 2) (h3 : k3 ≤ xs.count 3) :
    ∃ ys : List ℕ, (1 :: xs).Perm (ys ++ seed k1 k2 k3) ∧ ∀ y ∈ ys, y ≤ b := by
  refine ⟨xs.diff (blocks k1 k2 k3), List.perm_iff_count.mpr ?_, ?_⟩
  · intro i
    have h : (blocks k1 k2 k3).count i ≤ xs.count i := by
      by_cases hi : 1 = i
      · subst i; simpa [blocks, List.count_replicate] using h1
      by_cases hj : 2 = i
      · subst i; simpa [blocks, List.count_replicate] using h2
      by_cases hk : 3 = i
      · subst i; simpa [blocks, List.count_replicate] using h3
      simp [blocks, List.count_replicate, hi, hj, hk]
    simp only [seed, List.count_append, List.count_cons, List.count_diff, List.count_nil]
    omega
  · intro y hy
    apply hb y
    rw [← List.count_pos_iff] at hy ⊢
    rw [List.count_diff] at hy
    omega

/-! ## Finite certificate

`H` is the final computed cost. `left` and `right` are nonnegative window
radii. The grid unit is `1 / Q`. The kernel table is indexed by the original
sample space, so no assumption on the lift outside the support is needed.
We allow the three seed magnitudes even when `b` is smaller than three. -/

structure Certificate (X : Type) (b : ℕ) where
  H : ℕ
  left : ℕ
  right : ℕ
  Q : ℕ
  ratio : ℝ
  growth : ℝ
  table : Fin (H + 1) → Fin (left + right + 1) → ℕ
  weights : Fin (max b 3 + 1) → X → ℕ

variable {b k1 k2 k3 : ℕ} {a : ℤ} {C z : ℝ} {χ : Law X} {v : X → ℤ}

namespace Certificate
variable (D : Certificate X b)

def window : Finset ℤ := Finset.Icc (-(D.left : ℤ)) (D.right : ℤ)

/-- One grid unit outside the stored rectangle. No wraparound at an edge. -/
def word (s : ℕ) (d : ℤ) : ℕ :=
  if h : s ≤ D.H ∧ d ∈ D.window then
    D.table ⟨s, by omega⟩ ⟨(d + D.left).toNat, by
      have hd := Finset.mem_Icc.mp h.2
      omega⟩
  else 1

def value (s : ℕ) (d : ℤ) : ℝ := D.word s d / (D.Q : ℝ)

def coeff (x : ℕ) (y : X) : ℕ :=
  if h : x ≤ max b 3 then D.weights ⟨x, by omega⟩ y else 0

def dot (v : X → ℤ) (s x : ℕ) (d : ℤ) : ℕ :=
  ∑ y, D.coeff x y * D.word s (d - (x : ℤ) * v y)

/-- The checker adds `Q - 1` once, after accumulating a whole dot product. -/
def RowOK (v : X → ℤ) (s x : ℕ) : Prop :=
  ∀ d ∈ D.window, (D.dot v s x d + (D.Q - 1)) / D.Q ≤ D.word (s + x*x) d

/-- Before reaching `cost (seed ...)`, check just the edges on the seed path. -/
def PathOK (v : X → ℤ) : List ℕ → Prop
  | [] => True
  | x :: xs => PathOK v xs ∧ D.RowOK v (cost xs) x

end Certificate

/-- All tests have finite ranges. The moment and endpoint tests justify the
one-unit padding. `advance` checks *each* candidate for the pointwise maximum.
The `peak` test needs no condition that `a` is in the window. -/
structure Valid (χ : Law X) (v : X → ℤ) (z : ℝ) (b : ℕ) (a : ℤ)
    (k1 k2 k3 : ℕ) (C : ℝ) (D : Certificate X b) : Prop where
  scale_pos : 0 < D.Q
  ratio_ge : 1 ≤ D.ratio
  growth_ge : 1 ≤ D.growth
  left_test : 2 * (D.Q : ℝ) ≤ z ^ D.left
  right_test : 2 * (D.Q : ℝ) * D.growth ^ D.H ≤ D.ratio ^ D.right
  lower : ∀ x : ℕ, 0 < x → x ≤ max b 3 → 1 ≤ mgf χ v z x
  upper : ∀ x : ℕ, 0 < x → x ≤ max b 3 →
    mgf χ v (z * D.ratio) x ≤ mgf χ v z x * D.growth ^ (x*x)
  coeff_ge : ∀ x : ℕ, 0 < x → x ≤ max b 3 → ∀ y,
    kernel χ v z x y ≤ D.coeff x y / (D.Q : ℝ)
  initial : ∀ d ∈ D.window, overshoot z d ≤ D.value 0 d
  seed_le : cost (seed k1 k2 k3) ≤ D.H
  seed_rows : D.PathOK v (seed k1 k2 k3)
  advance : ∀ s x : ℕ, cost (seed k1 k2 k3) ≤ s → 0 < x → x ≤ b →
    s + x*x ≤ D.H → D.RowOK v s x
  unit_le : 1 / (D.Q : ℝ) ≤ C
  peak : ∀ s : ℕ, cost (seed k1 k2 k3) ≤ s → s ≤ D.H → D.value s a ≤ C
  stop : ∀ s : ℕ, cost (seed k1 k2 k3) ≤ s → s ≤ D.H → D.H < s + b*b →
    ∀ d ∈ D.window, D.value s d ≤ C

variable {D : Certificate X b}

/-! ## Exact bounds behind the two exterior tests -/

/-- Exponentials diagonalize a tilted convolution. -/
theorem step_exp {r : ℝ} (hr : 0 < r) (A : ℝ) (x : ℕ) (d : ℤ) :
    step χ v z x (fun t => A * r ^ (-t)) d =
      A * (mgf χ v (z * r) x / mgf χ v z x) * r ^ (-d) := by
  simp only [step, kernel, mgf, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show -(d - (x : ℤ) * v y) = (x : ℤ) * v y + -d by omega,
    zpow_add₀ hr.ne', mul_zpow]
  ring

private theorem step_left (hz : 0 < z) {x : ℕ} (hm : 1 ≤ mgf χ v z x) (d : ℤ) :
    step χ v z x (fun t => 2 * z ^ t) d ≤ 2 * z ^ d := by
  have he := step_exp (χ := χ) (v := v) (z := z) (inv_pos.mpr hz) 2 x d
  have hone : mgf χ v 1 x = 1 := by simp [mgf, χ.total]
  simp only [inv_zpow, zpow_neg, inv_inv, mul_inv_cancel₀ hz.ne', hone] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) ((div_le_one (mgf_pos χ v hz _)).mpr hm))
    (zpow_pos hz d).le

private theorem step_right (hz : 0 < z) {x : ℕ} {g r : ℝ} (hg : 1 ≤ g) (hr : 1 ≤ r)
    (hm : mgf χ v (z*r) x ≤ mgf χ v z x * g ^ (x*x)) (s : ℕ) (d : ℤ) :
    step χ v z x (fun t => 2 * g ^ s * r ^ (-t)) d ≤ 2 * g ^ (s + x*x) * r ^ (-d) := by
  have hr' := zero_lt_one.trans_le hr
  have hg' := zero_lt_one.trans_le hg
  rw [step_exp hr', pow_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zpow_pos hr' _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_iff₀ (mgf_pos χ v hz _)).mpr (by rwa [mul_comm (g ^ _)])

/-- Induction invariant for an exact function at cost `s`. The exponential
bounds are for the exact function, **not** for rounded rows. -/
structure Fits (D : Certificate X b) (z : ℝ) (s : ℕ) (f : ℤ → ℝ) : Prop where
  left : ∀ d, f d ≤ 2 * z ^ d
  right : ∀ d, f d ≤ 2 * D.growth ^ s * D.ratio ^ (-d)
  inside : ∀ d ∈ D.window, f d ≤ D.value s d

namespace Valid
variable (h : Valid χ v z b a k1 k2 k3 C D)
include h

private theorem scale_pos_real : 0 < (D.Q : ℝ) := by exact_mod_cast h.scale_pos

/-- The endpoint tests suffice at every exterior offset through `H`. -/
theorem le_row (hz : 1 < z) {s : ℕ} {f : ℤ → ℝ} (hs : s ≤ D.H)
    (hf : Fits D z s f) (d : ℤ) : f d ≤ D.value s d := by
  by_cases hd : d ∈ D.window
  · exact hf.inside d hd
  have hw : D.word s d = 1 := by simp [Certificate.word, hd]
  rw [Certificate.value, hw, Nat.cast_one]
  rw [Certificate.window, Finset.mem_Icc] at hd
  have hz' := zero_lt_one.trans hz
  have hr := zero_lt_one.trans_le h.ratio_ge
  by_cases hl : d < -(D.left : ℤ)
  · refine (hf.left d).trans ?_
    calc
      _ ≤ 2 * z ^ (-(D.left : ℤ)) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hz.le hl.le) (by norm_num)
      _ ≤ 1 / (D.Q : ℝ) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h.scale_pos_real,
          one_mul]
        exact h.left_test
  · have hright : -d ≤ -(D.right : ℤ) := by omega
    refine (hf.right d).trans ?_
    calc
      _ ≤ 2 * D.growth ^ D.H * D.ratio ^ (-(D.right : ℤ)) := by
        have hg := zero_lt_one.trans_le h.growth_ge
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.growth_ge hs) (by norm_num))
          (zpow_le_zpow_right₀ h.ratio_ge hright) (zpow_pos hr _).le (by positivity)
      _ ≤ 1 / (D.Q : ℝ) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h.scale_pos_real,
          one_mul, mul_right_comm]
        exact h.right_test

/-! ## From the integer checks to the exact convolution -/

/-- Upward rounding of the coefficients and a *single* upward rounding of
an integer dot product give a supersolution for the real operator. -/
theorem rounded_step {s x : ℕ} (hx : 0 < x) (hxb : x ≤ max b 3)
    (ok : D.RowOK v s x) {d : ℤ} (hd : d ∈ D.window) :
    step χ v z x (D.value s) d ≤ D.value (s + x*x) d := by
  have hdot : D.dot v s x d ≤ D.word (s + x*x) d * D.Q := by
    have hceil := (Nat.div_le_iff_le_mul h.scale_pos).mp (ok d hd)
    have := h.scale_pos
    omega
  calc
    _ ≤ ∑ y, D.coeff x y / (D.Q : ℝ) * D.value s (d - (x : ℤ) * v y) := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_right (h.coeff_ge x hx hxb y) (by
        unfold Certificate.value
        positivity)
    _ = (D.dot v s x d : ℝ) / D.Q / D.Q := by
      rw [Certificate.dot, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Nat.cast_mul, Certificate.value]
      ring
    _ ≤ D.value (s + x*x) d := by
      apply div_le_div_of_nonneg_right _ h.scale_pos_real.le
      exact (div_le_iff₀ h.scale_pos_real).mpr (by exact_mod_cast hdot)

private theorem fits_initial (hz : 1 < z) : Fits D z 0 (overshoot z) := by
  refine ⟨overshoot_le_left (zero_lt_one.trans hz), ?_, h.initial⟩
  intro d
  rw [pow_zero, mul_one]
  by_cases hd : d ≤ 0
  · exact (overshoot_le_two hz.le d).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_zpow₀ h.ratio_ge (by omega)))
  · have hr := zero_lt_one.trans_le h.ratio_ge
    simp only [overshoot, ite_eq_right hd, ite_eq_right (mt Int.le_of_lt hd), add_zero, mul_zero]
    positivity

private theorem fits_next (hz : 1 < z) {s x : ℕ} {f : ℤ → ℝ}
    (hx : 0 < x) (hxb : x ≤ max b 3) (hs : s + x*x ≤ D.H)
    (ok : D.RowOK v s x) (hf : Fits D z s f) :
    Fits D z (s + x*x) (step χ v z x f) := by
  have hz' := zero_lt_one.trans hz
  constructor
  · intro d
    exact (step_mono χ v hz' x hf.left d).trans (step_left hz' (h.lower x hx hxb) d)
  · intro d
    exact (step_mono χ v hz' x hf.right d).trans
      (step_right hz' h.growth_ge h.ratio_ge (h.upper x hx hxb) s d)
  · intro d hd
    exact (step_mono χ v hz' x (h.le_row hz (by omega) hf) d).trans (h.rounded_step hx hxb ok hd)

private theorem fits_path (hz : 1 < z) (xs : List ℕ)
    (hb : ∀ x ∈ xs, 0 < x ∧ x ≤ max b 3) (hs : cost xs ≤ D.H) (ok : D.PathOK v xs) :
    Fits D z (cost xs) (run χ v z xs (overshoot z)) := by
  induction xs with
  | nil => exact h.fits_initial hz
  | cons x xs ih =>
    rw [Certificate.PathOK] at ok
    rw [cost] at hs
    obtain ⟨hx, hxb⟩ := hb x List.mem_cons_self
    exact h.fits_next hz hx hxb hs ok.2 (ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))
      (by omega) ok.1)

/-- Through the horizon, the row at the sum of squares bounds the actual
run. A zero is the identity, so it requires neither a row nor a strict
increase of the cost. -/
theorem fits_row (hz : 1 < z) (ys : List ℕ) (hb : ∀ y ∈ ys, y ≤ b)
    (hs : cost (ys ++ seed k1 k2 k3) ≤ D.H) :
    Fits D z (cost (ys ++ seed k1 k2 k3)) (run χ v z (ys ++ seed k1 k2 k3) (overshoot z)) := by
  induction ys with
  | nil =>
    apply h.fits_path hz (seed k1 k2 k3) _ h.seed_le h.seed_rows
    intro x hx
    simp [seed, blocks] at hx
    omega
  | cons x xs ih =>
    simp only [List.cons_append, cost, run] at hs ⊢
    have hf := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)) (by omega)
    by_cases hx : x = 0
    · simpa only [hx, zero_mul, Nat.add_zero, step_zero χ v (zero_lt_one.trans hz)] using hf
    have hxb := hb x List.mem_cons_self
    have hpos : 0 < x := Nat.pos_of_ne_zero hx
    have hbase : cost (seed k1 k2 k3) ≤ cost (xs ++ seed k1 k2 k3) := by
      rw [cost_append]; omega
    exact h.fits_next hz hpos (hxb.trans (le_max_left _ _)) hs
      (h.advance _ x hbase hpos hxb hs) hf

/-! ## Finite stopping criterion -/

private theorem in_band (hz : 1 < z) (ys : List ℕ) (hb : ∀ y ∈ ys, y ≤ b)
    (hs : cost (ys ++ seed k1 k2 k3) ≤ D.H) (hlast : D.H < cost (ys ++ seed k1 k2 k3) + b*b)
    (d : ℤ) : run χ v z (ys ++ seed k1 k2 k3) (overshoot z) d ≤ C := by
  refine (h.le_row hz hs (h.fits_row hz ys hb hs) d).trans ?_
  by_cases hd : d ∈ D.window
  · exact h.stop _ (by rw [cost_append]; omega) hs hlast d hd
  · simpa [Certificate.value, Certificate.word, hd] using h.unit_le

/-- For any cost beyond `H`, deleting the outer factor leaves a cost in the
last `b²` rows or still beyond `H`. Induction is on the list, not on the
cost, so this also works when the factor is zero. No rounded operator is
used beyond `H`: the *exact* operator preserves a constant upper bound. -/
theorem last_and_later (hz : 1 < z) (ys : List ℕ) (hb : ∀ y ∈ ys, y ≤ b)
    (hlast : D.H < cost (ys ++ seed k1 k2 k3) + b*b) (d : ℤ) :
    run χ v z (ys ++ seed k1 k2 k3) (overshoot z) d ≤ C := by
  induction ys generalizing d with
  | nil => exact h.in_band hz [] hb h.seed_le hlast d
  | cons x xs ih =>
    by_cases hs : cost ((x :: xs) ++ seed k1 k2 k3) ≤ D.H
    · exact h.in_band hz (x :: xs) hb hs hlast d
    have hx := hb x List.mem_cons_self
    have hp : D.H < cost (xs ++ seed k1 k2 k3) + b*b := by
      rw [List.cons_append, cost] at hs
      exact (lt_of_not_ge hs).trans_le (Nat.add_le_add_left (Nat.mul_le_mul hx hx) _)
    have hz' := zero_lt_one.trans hz
    rw [List.cons_append, run]
    exact (step_mono χ v hz' x (ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)) hp) d).trans_eq
      (step_const χ v hz' x C d)

end Valid
end DP

/-- Soundness of the finite one-shift DP certificate for an arbitrary list of
magnitudes. There is no length, total cost, ordering or tail hypothesis. -/
theorem run_le_of_certificate {χ : Law X} {v : X → ℤ} {z : ℝ} {b : ℕ} {a : ℤ}
    {k1 k2 k3 : ℕ} {C : ℝ} {D : DP.Certificate X b} (hz : 1 < z)
    (h : DP.Valid χ v z b a k1 k2 k3 C D) (xs : List ℕ) (hb : ∀ x ∈ xs, x ≤ b)
    (h1 : k1 ≤ xs.count 1) (h2 : k2 ≤ xs.count 2) (h3 : k3 ≤ xs.count 3) :
    run χ v z (1 :: xs) (overshoot z) a ≤ C := by
  obtain ⟨ys, hp, hy⟩ := DP.perm_seed hb h1 h2 h3
  rw [run_perm χ v z hp]
  by_cases hs : DP.cost (ys ++ DP.seed k1 k2 k3) ≤ D.H
  · exact (h.le_row hz hs (h.fits_row hz ys hy hs) a).trans
      (h.peak _ (by rw [DP.cost_append]; omega) hs)
  · exact h.last_and_later hz ys hy (by omega) a

end
end GHS25.Selector.OneShift
