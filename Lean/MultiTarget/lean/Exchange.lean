import TwoSwaps
import TwoMarks

/-! Take the difference of the two acceptance probabilities before bounding the
cost of a repeated pair. This pays one copy of each collision probability.
All four auxiliary tapes in the output are independent of one another and
of the challenge messages, salts, encryption coins and keys. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Exchange
open Finset TwoSwaps
open scoped Classical
noncomputable section

set_option maxHeartbeats 80000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000
set_option linter.unusedSectionVars false

section Mean
variable {I B : Type} [Fintype I] [Fintype B]

theorem lift_abs {f g : I → ℝ} (h : ∀ i, |f i| ≤ g i) :
    |uniform f| ≤ uniform g := by
  rw [uniform,uniform, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun i _ => h i))) (Nat.cast_nonneg _)

theorem diff (f g : I → ℝ) :
    uniform f - uniform g = uniform (fun i => f i - g i) := by
  simp only [uniform,sum_sub_distrib,sub_div]

theorem plus (f g : I → ℝ) :
    uniform (fun i => f i + g i) = uniform f + uniform g := by
  simp only [uniform,sum_add_distrib,add_div]

theorem scale (c : ℝ) (f : I → ℝ) :
    uniform (fun i => c * f i) = c * uniform f := by
  simp only [uniform,← mul_sum,mul_div_assoc]

theorem const [Nonempty I] (c : ℝ) : uniform (fun _ : I => c) = c := by
  have nz : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform,mul_div_cancel_left₀ _ nz]

theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem pos {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ uniform f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem flip (f : I → B → ℝ) :
    uniform (fun i => uniform (f i)) = uniform (fun b => uniform (fun i => f i b)) := by
  simp only [uniform, ←sum_div, div_div]
  rw [sum_comm,mul_comm]

theorem abs_le_one [Nonempty I] {f : I → ℝ} (h : ∀ i, |f i| ≤ 1) : |uniform f| ≤ 1 :=
  (lift_abs (g:=fun _ => 1) h).trans_eq (const _)

end Mean

section Tape
variable {J X M : Type} [Fintype J] [Fintype X] [Fintype M] [Nonempty M]

/-- A fresh value per slot may be sampled by replacing distinct table entries
with a fresh tape and discarding the old values. -/
theorem redraw (x : J → X) (inj : Function.Injective x)
    (f : (X → M) → (J → M) → ℝ) :
    uniform (fun g => f g (g ∘ x)) =
      uniform (fun g => uniform (fun k => f (Patch.patch x g k) k)) := by
  unfold uniform
  rw [Patch.presample x inj f, ← sum_div, div_div, mul_comm]

end Tape

set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq
variable {J D M S C : Type} [Fintype J] [Fintype D] [Fintype M] [Nonempty M]
  [Fintype S] [Fintype C]

abbrev G (D M S : Type) := D × M × S → M
abbrev F (C S M : Type) := C × S × M → M
abbrev Pay (J D M S C : Type) := G D M S → F C S M → (J → M) → ℝ
abbrev Test (J D M S C : Type) := G D M S → F C S M → (J → M) → (J → M) → ℝ

variable (dg : J → D) (body : J → C) (s : J → S) (m : J → M)
def addr (j : J) := (dg j,m j,s j)
def final (k : J → M) (j : J) := (body j,s j,k j)
def keys (pad : M → Equiv.Perm M) (a : J → M) (j : J) := pad (a j) (m j)
def Good (m : J → M) := Function.Injective (fun j => ((),m j,s j))

def arm (score : Pay J D M S C) (b : Bool) : ℝ :=
  uniform fun g : G D M S => uniform fun f : F C S M => uniform fun v : J → M =>
    score g f (if b then f ∘ final body s (g ∘ addr dg s m) else v)

def fromPre (score : Pay J D M S C) (g : G D M S) (k : J → M) : ℝ :=
  uniform fun f : F C S M => uniform fun v : J → M =>
    score g f (f ∘ final body s k) - score g f v

theorem arm_diff (score : Pay J D M S C) :
    arm dg body s m score true - arm dg body s m score false =
      uniform (fun g => fromPre body s score g (g ∘ addr dg s m)) := by
  simp only [arm,fromPre, Bool.false_eq_true, ↓reduceIte, diff]

theorem fromPre_short (score : Pay J D M S C)
    (prob : ∀ g f v, 0 ≤ score g f v ∧ score g f v ≤ 1)
    (g : G D M S) (k : J → M) :
    |fromPre body s score g k| ≤ 1 := by
  apply abs_le_one
  intro f
  apply abs_le_one
  intro v
  have p := prob g f (f ∘ final body s k)
  have q := prob g f v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fromPre_swap (score : Pay J D M S C)
    (g : G D M S) (k : J → M) (good : Good s k) :
    fromPre body s score g k =
      uniform fun f => uniform fun v =>
        score g (Patch.patch (final body s k) f v) v - score g f v := by
  have h := redraw (final body s k) (final_injective body s k good) (score g)
  simp only [fromPre, ← diff, const]
  exact congrArg (· - uniform (fun i => uniform (score g i))) h

theorem compare (pad : M → Equiv.Perm M)
    (pads : ∀ f : (J → M) → ℝ, (∑ a : J → M, f (fun j => pad (a j) (m j))) = ∑ k, f k)
    (score : Pay J D M S C) (gap : Test J D M S C)
    (prob : ∀ g f v, 0 ≤ score g f v ∧ score g f v ≤ 1)
    (nn : ∀ g f a v, 0 ≤ gap g f a v)
    (matched : ∀ g f a v, Good s m → Good s (keys m pad a) →
      |score (Patch.patch (addr dg s m) g (keys m pad a))
        (Patch.patch (final body s (keys m pad a)) f v) v -
       score (Patch.patch (addr dg s m) g (keys m pad a)) f v| ≤ 2 * gap g f a v) :
    |arm dg body s m score true - arm dg body s m score false| ≤
      pairCost s m + uniform (pairCost s (M:=M)) +
        2 * uniform (fun g => uniform fun f => uniform fun a => uniform fun v => gap g f a v) := by
  rw [arm_diff]
  by_cases hm : Good s m
  · have inj := derive_injective dg s m hm
    have hzero : pairCost s m = 0 := ite_eq_left hm
    rw [hzero,zero_add]
    apply le_of_eq_of_le (congrArg (fun y : ℝ => |y|) (redraw (addr dg s m) inj (fromPre body s score)))
    have rep (f : (J → M) → ℝ) : uniform f = uniform (fun a => f (keys m pad a)) :=
      congrArg (· / (Fintype.card (J → M):ℝ)) (pads f).symm
    have inside (g : G D M S) :
        |uniform (fun k => fromPre body s score (Patch.patch (addr dg s m) g k) k)| ≤
          uniform (pairCost s (M:=M)) +
            2 * uniform (fun f => uniform fun a => uniform fun v => gap g f a v) := by
      rw [flip (fun f a => uniform (fun v => gap g f a v)),rep (pairCost s (M:=M)),
        rep (fun k => fromPre body s score (Patch.patch (addr dg s m) g k) k),← scale,← plus]
      apply lift_abs
      intro a
      by_cases hk : Good s (keys m pad a)
      · have hz : pairCost s (keys m pad a) = 0 := ite_eq_left hk
        rw [hz,zero_add,fromPre_swap body s _ _ _ hk,← scale]
        apply lift_abs
        intro f
        rw [← scale]
        exact lift_abs fun v => matched g f a v hm hk
      · have ho : pairCost s (keys m pad a) = 1 := ite_eq_right hk
        rw [ho]
        apply (fromPre_short body s score prob _ _).trans
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (pos fun f => pos fun v => nn g f a v))
    exact (lift_abs inside).trans_eq (by rw [plus,const,scale])
  · have ho : pairCost s m = 1 := ite_eq_right hm
    rw [ho]
    apply (abs_le_one (fun g => fromPre_short body s score prob g _)).trans
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right _)
    · exact mul_nonneg (by norm_num) (pos fun g => pos fun f => pos fun a => pos fun v => nn g f a v)
    · apply pos
      intro k
      unfold pairCost
      split <;> norm_num

end
end Frodo.Security.QuantumPuncture.Rewind.Exchange
