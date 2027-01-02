import LowHeight
import MarkDot

/-! Path lengths through the bit expressions for arithmetic and comparisons.
The stack cost for independent subexpressions depends on the longer path. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open NormalForm.BitCircuit
open Source.Adaptive.Readout (both disj either)
open private Word.get Word.carry Word.row Word.rows Word.tree from MarkWord
variable {I A : Type} {d m n s t : ℕ} {a b : Word.Bus I d}

theorem height_le_size (e : Expr I) : height e ≤ e.size := by
  induction e with
  | var | bit => exact le_rfl
  | lut _ _ _ _ ha hb hc =>
    rw [height,Expr.size]
    exact Nat.succ_le_succ (max_le (by omega) (max_le (by omega) (by omega)))

theorem lut_le {x y z : Expr I} {f : Bool → Bool → Bool → Bool}
    (hx : height x ≤ s) (hy : height y ≤ s) (hz : height z ≤ s) :
    height (.lut f x y z) ≤ s+1 := by
  rw [height]
  exact Nat.succ_le_succ (max_le hx (max_le hy hz))

theorem disj_le {f : A → Expr I} (hf : ∀ i, height (f i) ≤ s) (l : List A) :
    height (disj f l) ≤ s + l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [disj, either, List.length_cons, ← Nat.add_assoc]
    exact lut_le ((hf i).trans (Nat.le_add_right _ _)) ih (Nat.zero_le _)

/-- A common bound on the depth of all bits of a word. -/
def Depth (a : Word.Bus I d) (s : ℕ) := ∀ i, height (a i) ≤ s

theorem Depth.mono (ha : Depth a s) (h : s ≤ t) : Depth a t :=
  fun i => (ha i).trans h

private theorem get_le (ha : Depth a s) (i : ℕ) : height (Word.get a i) ≤ s := by
  unfold Word.get
  split
  · exact ha _
  · exact Nat.zero_le _

private theorem carry_le (ha : Depth a s) (hb : Depth b s) (i : ℕ) :
    height (Word.carry a b i) ≤ s + i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Word.carry]
    exact lut_le ((get_le ha i).trans (Nat.le_add_right _ _))
      ((get_le hb i).trans (Nat.le_add_right _ _)) ih

theorem Depth.add (ha : Depth a s) (hb : Depth b s) :
    Depth (Word.add a b) (s+d) := by
  intro i
  unfold Word.add
  refine le_trans ?_ (Nat.add_le_add_left i.isLt s)
  exact lut_le ((ha i).trans (Nat.le_add_right _ _))
    ((hb i).trans (Nat.le_add_right _ _)) (carry_le ha hb i.val)

private theorem row_le (ha : Depth a s) (hb : Depth b s) (k : ℕ) :
    Depth (Word.row a b k) (s+1) := by
  intro i
  unfold Word.row both
  refine lut_le (get_le hb k) ?_ (Nat.zero_le _)
  split
  · exact Nat.zero_le _
  · exact get_le ha _

private theorem rows_le (ha : Depth a s) (hb : Depth b s) (k : ℕ) :
    Depth (Word.rows a b k) (s+1+d*k) := by
  induction k with
  | zero => exact fun _ => Nat.zero_le _
  | succ k ih =>
    rw [Word.rows,Nat.mul_succ,← Nat.add_assoc]
    exact ih.add ((row_le ha hb k).mono (Nat.le_add_right _ _))

theorem Depth.mul (ha : Depth a s) (hb : Depth b s) :
    Depth (Word.mul a b) (s+1+d*d) := rows_le ha hb d

theorem eq_le (ha : Depth a s) (hb : Depth b s) :
    height (Word.eq a b) ≤ s+1+d+1 := by
  unfold Word.eq
  refine lut_le ?_ (Nat.zero_le _) (Nat.zero_le _)
  have h (i : Fin d) : height (.lut (fun x y _ => decide (x ≠ y))
      (a i) (b i) (.bit false)) ≤ s+1 := lut_le (ha i) (hb i) (Nat.zero_le _)
  simpa only [List.length_finRange] using disj_le h (List.finRange d)

private theorem tree_le (ha : Depth a s) (is : List (Fin d))
    (g : (Fin d → Bool) → Bool) : height (Word.tree a is g) ≤ s + is.length := by
  induction is generalizing g with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [Word.tree, List.length_cons, ← Nat.add_assoc]
    exact lut_le ((ha i).trans (Nat.le_add_right _ _)) (ih _) (ih _)

theorem Depth.lookup (ha : Depth a s) (f : Fin (2^d) → Fin (2^m)) :
    Depth (Word.lookup f a) (s+d) := by
  intro i
  unfold Word.lookup
  apply le_trans (tree_le ha _ _)
  rw [List.length_finRange]

/-- A tree with at most 2^r terms uses at most r word additions per path. -/
theorem balanced_le {a : A → Word.Bus I d} (ha : ∀ i, Depth (a i) s)
    (l : List A) (r : ℕ) (hl : l.length ≤ 2^r) :
    Depth (Word.balanced a l) (s+d*r) := by
  induction r generalizing l with
  | zero =>
    match l with
    | [] => rw [Word.balanced]; exact fun _ => Nat.zero_le _
    | [i] => rw [Word.balanced]; exact (ha i).mono (Nat.le_add_right _ _)
    | i :: j :: tail => simp only [List.length_cons, pow_zero] at hl; omega
  | succ r ih =>
    match l with
    | [] => rw [Word.balanced]; exact fun _ => Nat.zero_le _
    | [i] => rw [Word.balanced]; exact (ha i).mono (Nat.le_add_right _ _)
    | i :: j :: tail =>
      rw [pow_succ] at hl
      rw [Word.balanced,Nat.mul_succ,← Nat.add_assoc]
      refine (ih _ ?_).add (ih _ ?_)
      all_goals simp only [List.length_take,List.length_drop]; omega

theorem dot_le {a b : Fin n → Word.Bus I d} (ha : ∀ i, Depth (a i) s)
    (hb : ∀ i, Depth (b i) s) (r : ℕ) (hn : n ≤ 2^r) :
    Depth (Word.dot a b) (s+1+d*d+d*r) :=
  balanced_le (fun i => (ha i).mul (hb i)) (List.finRange n) r
    (by rwa [List.length_finRange])

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
