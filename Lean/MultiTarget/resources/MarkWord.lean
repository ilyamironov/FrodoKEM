import DirectEventBits
import QWord

/-! Little-endian Boolean expressions for fixed-width words. The sum and product
discard the carry above the last bit. Lookup branches on individual input bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
open NormalForm.BitCircuit
open Source.Adaptive.Readout (both disj disj_eval)
variable {I : Type} {d m : ℕ}

abbrev Bus (I : Type) (d : ℕ) := Fin d → Expr I

def Holds (x : I → Bool) (a : Bus I d) (v : Fin (2^d)) : Prop :=
  ∀ i, (a i).eval x = (BitVec.ofFin v).getLsbD i.val

def const (v : Fin (2^d)) : Bus I d :=
  fun i => .bit ((BitVec.ofFin v).getLsbD i.val)

theorem holds_const (x : I → Bool) (v : Fin (2^d)) : Holds x (const v) v :=
  fun _ => rfl

private def get (a : Bus I d) (i : ℕ) : Expr I :=
  if h : i < d then a ⟨i,h⟩ else .bit false

private def carry (a b : Bus I d) : ℕ → Expr I
  | 0 => .bit false
  | k+1 => .lut Bool.atLeastTwo (get a k) (get b k) (carry a b k)

def add (a b : Bus I d) : Bus I d :=
  fun i => .lut (fun x y c => x ^^ (y ^^ c)) (a i) (b i) (carry a b i.val)

private def row (a b : Bus I d) (k : ℕ) : Bus I d :=
  fun i => both (get b k) (if i.val < k then .bit false else get a (i.val-k))

private def rows (a b : Bus I d) : ℕ → Bus I d
  | 0 => fun _ => .bit false
  | k+1 => add (rows a b k) (row a b k)

def mul (a b : Bus I d) : Bus I d := rows a b d

section Arithmetic
private def Matches (x : I → Bool) (a : Bus I d) (v : BitVec d) :=
  ∀ i, (a i).eval x = v.getLsbD i.val

variable {x : I → Bool} {a b : Bus I d} {v w : BitVec d}

private theorem get_eval (ha : Matches x a v) (k : ℕ) :
    (get a k).eval x = v.getLsbD k := by
  unfold get
  split
  · exact ha _
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    rfl

private theorem carry_eval (ha : Matches x a v) (hb : Matches x b w) (k : ℕ) :
    (carry a b k).eval x = BitVec.carry k v w false := by
  induction k with
  | zero => rw [BitVec.carry_zero]; rfl
  | succ k ih => rw [carry,Expr.eval,get_eval ha,get_eval hb,ih,BitVec.carry_succ]

private theorem add_eval (ha : Matches x a v) (hb : Matches x b w) :
    Matches x (add a b) (v+w) := by
  intro i
  rw [add,Expr.eval,ha i,hb i,carry_eval ha hb,BitVec.getLsbD_add i.isLt]

private theorem row_eval (ha : Matches x a v) (hb : Matches x b w) (k : ℕ) :
    Matches x (row a b k) (if w.getLsbD k then v <<< k else 0) := by
  intro i
  have sub : i.val-k < d := by omega
  cases hw : w.getLsbD k <;> by_cases h : i.val < k <;>
    simp [row,both,h,Expr.eval,get_eval ha,get_eval hb,hw,i.isLt,sub]

private theorem mul_eval (ha : Matches x a v) (hb : Matches x b w) :
    Matches x (mul a b) (v*w) := by
  have step (k : ℕ) : Matches x (rows a b k)
      (Arithmetic.Word.total d k (Arithmetic.Word.rows v w k (Arithmetic.Word.zeroStack d k)).1) := by
    induction k with
    | zero =>
      intro i
      simp [rows,Arithmetic.Word.total,Expr.eval]
    | succ k ih =>
      rw [rows,Arithmetic.Word.total_succ]
      exact add_eval ih (row_eval ha hb k)
  rw [mul,←Arithmetic.Word.total_mul]
  exact step d

end Arithmetic

variable {x : I → Bool} {a b : Bus I d} {v w : Fin (2^d)}

theorem Holds.add (ha : Holds x a v) (hb : Holds x b w) :
    Holds x (add a b) (v+w) :=
  add_eval (v:=BitVec.ofFin v) (w:=BitVec.ofFin w) ha hb

theorem Holds.mul (ha : Holds x a v) (hb : Holds x b w) :
    Holds x (mul a b) (v*w) :=
  mul_eval (v:=BitVec.ofFin v) (w:=BitVec.ofFin w) ha hb

def eq (a b : Bus I d) : Expr I :=
  .lut (fun z _ _ => !z)
    (disj (fun i => .lut (fun x y _ => decide (x ≠ y)) (a i) (b i) (.bit false))
      (List.finRange d)) (.bit false) (.bit false)

theorem eq_true (ha : Holds x a v) (hb : Holds x b w) :
    (eq a b).eval x = true ↔ v = w := by
  rw [eq,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,Ne,disj_eval]
  simp only [Expr.eval,List.mem_finRange,
    true_and,ha _,hb _,decide_eq_true_eq,not_exists,not_not]
  constructor
  · intro h
    have e : BitVec.ofFin v = BitVec.ofFin w :=
      BitVec.eq_of_getLsbD_eq (fun i hi => h ⟨i,hi⟩)
    exact congrArg BitVec.toFin e
  · rintro rfl i
    rfl

private def tree (a : Bus I d) : List (Fin d) → ((Fin d → Bool) → Bool) → Expr I
  | [],g => .bit (g (fun _ => false))
  | i::is,g => .lut (fun z t f => if z then t else f) (a i)
      (tree a is (fun y => g (Function.update y i true)))
      (tree a is (fun y => g (Function.update y i false)))

private theorem tree_eval (x : I → Bool) (a : Bus I d) (is : List (Fin d))
    (g : (Fin d → Bool) → Bool) :
    (tree a is g).eval x = g (fun i => if i ∈ is then (a i).eval x else false) := by
  induction is generalizing g with
  | nil => simp [tree,Expr.eval]
  | cons i is ih =>
    rw [tree,Expr.eval,ih,ih]
    cases h : (a i).eval x <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      apply congrArg g <;> funext j <;> by_cases e : j = i
    all_goals simp [e,h]

private def word (y : Fin d → Bool) : Fin (2^d) :=
  ((BitVec.ofBoolListLE (List.ofFn y)).cast (by simp) : BitVec d).toFin

private theorem word_bits (v : Fin (2^d)) :
    word (fun i : Fin d => (BitVec.ofFin v).getLsbD i.val) = v := by
  unfold word
  change _ = (BitVec.ofFin v).toFin
  apply congrArg BitVec.toFin
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [hi]

/-- Compile a fixed table into one binary decision tree per output bit. -/
def lookup (f : Fin (2^d) → Fin (2^m)) (a : Bus I d) : Bus I m :=
  fun i => tree a (List.finRange d) (fun y => (BitVec.ofFin (f (word y))).getLsbD i.val)

theorem Holds.lookup (ha : Holds x a v) (f : Fin (2^d) → Fin (2^m)) :
    Holds x (lookup f a) (f v) := by
  intro i
  rw [Word.lookup,tree_eval]
  simp only [List.mem_finRange,ite_true,ha _,word_bits]

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
