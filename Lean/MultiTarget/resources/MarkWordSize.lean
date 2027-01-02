import MarkWord

/-! Formula size counts the ternary Boolean nodes in the expanded expression.
A ripple sum at bit i reads each position up to i once. For multiplication,
tracking i and the number of partial products yields a binomial bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
open NormalForm.BitCircuit
open Source.Adaptive.Readout (both disj disj_size)
open private Word.get carry row rows tree from MarkWord
variable {I : Type} {d m L R : ℕ} {a b : Bus I d}

/-- The same upper bound on every output bit of a word. -/
def Bound (a : Bus I d) (L : ℕ) : Prop := ∀ i, (a i).size ≤ L

def addBound (d L R : ℕ) := d*(L+R+1)
def eqBound (d L R : ℕ) := d*(L+R+2)+1
def mulBound (d L R : ℕ) := (Nat.choose (2*d) d - 1)*(L+R+2)
def lookupBound (d L : ℕ) := (2^d-1)*(L+1)

theorem bound_const (v : Fin (2^d)) : Bound (I:=I) (const v) 0 :=
  fun _ => le_rfl

theorem Bound.mono (ha : Bound a L) (h : L ≤ R) : Bound a R :=
  fun i => (ha i).trans h

private theorem get_size (ha : Bound a L) (i : ℕ) : (Word.get a i).size ≤ L := by
  unfold Word.get
  split
  · exact ha _
  · exact Nat.zero_le _

theorem add_first (a b : Bus I d) (h : 0 < d) :
    (add a b ⟨0,h⟩).size = (a ⟨0,h⟩).size + (b ⟨0,h⟩).size + 1 := rfl

theorem add_next (a b : Bus I d) (i : ℕ) (h : i+1 < d) :
    (add a b ⟨i+1,h⟩).size = (a ⟨i+1,h⟩).size + (b ⟨i+1,h⟩).size +
      (add a b ⟨i,by omega⟩).size + 1 := by
  simp only [add,Expr.size,carry,Word.get,dite_eq_left (show i < d by omega)]

theorem Bound.add (ha : Bound a L) (hb : Bound b R) : Bound (add a b) (addBound d L R) := by
  rintro ⟨i,hi⟩
  refine le_trans ?_ (Nat.mul_le_mul_right (L+R+1) (show i+1 ≤ d from hi))
  induction i with
  | zero =>
    rw [add_first,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (ha _) (hb _)) 1
  | succ i ih =>
    rw [add_next,Nat.succ_mul]
    have := ih (by omega)
    have := ha ⟨i+1,hi⟩
    have := hb ⟨i+1,hi⟩
    omega

theorem eq_size (ha : Bound a L) (hb : Bound b R) :
    (eq a b).size ≤ eqBound d L R := by
  let f : Fin d → Expr I := fun i =>
    .lut (fun x y _ => decide (x ≠ y)) (a i) (b i) (.bit false)
  have cheap (i : Fin d) : (f i).size ≤ L+R+1 := by
    simp only [f,Expr.size]
    have := ha i
    have := hb i
    omega
  have h := disj_size f (List.finRange d) cheap
  rw [List.length_finRange] at h
  exact Nat.add_le_add_right h 1

private theorem row_size (ha : Bound a L) (hb : Bound b R) (k : ℕ) :
    Bound (row a b k) (L+R+1) := by
  intro i
  have h := get_size hb k
  have g := get_size ha (i.val-k)
  unfold row both
  split <;> simp only [Expr.size] <;> omega

/-- The recurrence at row k+1 and bit i adds the preceding row at bit i,
the same row at bit i-1, and at most L+R+2 new nodes. -/
private theorem rows_size (ha : Bound a L) (hb : Bound b R) (k i : ℕ) (hi : i < d) :
    (rows a b k ⟨i,hi⟩).size + (L+R+2) ≤ Nat.choose (i+k+1) k * (L+R+2) := by
  induction k generalizing i with
  | zero => simp [rows,Expr.size]
  | succ k ih =>
    rw [rows]
    induction i with
    | zero =>
      rw [add_first,Nat.zero_add,Nat.choose_succ_succ,Nat.choose_self,Nat.add_mul,Nat.one_mul]
      have prev := ih 0 hi
      rw [Nat.zero_add] at prev
      have := row_size ha hb k ⟨0,hi⟩
      omega
    | succ i lower =>
      rw [add_next,Nat.choose_succ_succ,Nat.add_mul]
      have earlier := lower (by omega)
      have curr := ih (i+1) hi
      have part := row_size ha hb k ⟨i+1,hi⟩
      rw [show i+1+(k+1) = i+(k+1)+1 by omega]
      rw [show i+1+k+1 = i+(k+1)+1 by omega] at curr
      simp only [Nat.succ_eq_add_one]
      omega

theorem Bound.mul (ha : Bound a L) (hb : Bound b R) : Bound (mul a b) (mulBound d L R) := by
  rintro ⟨i,hi⟩
  rw [Word.mul,mulBound,Nat.sub_mul,Nat.one_mul]
  apply Nat.le_sub_of_add_le
  exact (rows_size ha hb d i hi).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose d (by omega)))

private theorem tree_size (ha : Bound a L) (is : List (Fin d)) (g : (Fin d → Bool) → Bool) :
    (tree a is g).size ≤ lookupBound is.length L := by
  induction is generalizing g with
  | nil => simp [tree,Expr.size,lookupBound]
  | cons i is ih =>
    have yes := ih (fun y => g (Function.update y i true))
    have no := ih (fun y => g (Function.update y i false))
    have root := ha i
    have count : 2^(is.length+1)-1 = (2^is.length-1) + (2^is.length-1) + 1 := by
      have := Nat.one_le_pow is.length 2 (by decide)
      rw [Nat.pow_succ]
      omega
    rw [tree,Expr.size,List.length_cons,lookupBound,count,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    unfold lookupBound at yes no
    omega

theorem Bound.lookup (ha : Bound a L) (f : Fin (2^d) → Fin (2^m)) :
    Bound (lookup f a) (lookupBound d L) := by
  intro i
  rw [Word.lookup]
  apply (tree_size ha _ _).trans
  rw [List.length_finRange]

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
