import MarkWordSize
import MarkDot

/-! A sum of n words has at most ceil(log₂ n) adder levels. Bounding each
output position separately counts the ripple paths through these levels. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
variable {I A : Type} {d n L R : ℕ}

def balancedBound (d n L : ℕ) :=
  let h := Nat.clog 2 n
  2^h * Nat.choose (d-1+h) h * (L+1) - 1

def dotBound (d n L R : ℕ) := balancedBound d n (mulBound d L R)

private def paths (h i L : ℕ) := 2^h * Nat.choose (i+h) h * (L+1)

private theorem paths_zero (h L : ℕ) :
    paths (h+1) 0 L = paths h 0 L + paths h 0 L := by
  simp only [paths,Nat.zero_add,Nat.choose_self,Nat.mul_one,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

private theorem paths_next (h i L : ℕ) :
    paths (h+1) (i+1) L =
      paths h (i+1) L + paths h (i+1) L + paths (h+1) i L := by
  unfold paths
  rw [←Nat.add_assoc (i+1) h 1,Nat.choose_succ_succ,Nat.mul_add (2^(h+1)),Nat.add_mul]
  simp only [Nat.succ_eq_add_one]
  rw [show i+(h+1) = i+1+h by omega]
  rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.add_mul]

private theorem paths_leaf (h i L : ℕ) : L+1 ≤ paths h i L :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.choose_pos (by omega)))

private theorem add_paths {a b : Bus I d} (h : ℕ)
    (ha : ∀ i : Fin d, (a i).size+1 ≤ paths h i.val L)
    (hb : ∀ i : Fin d, (b i).size+1 ≤ paths h i.val L) :
    ∀ i : Fin d, (add a b i).size+1 ≤ paths (h+1) i.val L := by
  rintro ⟨i,hi⟩
  induction i with
  | zero =>
    have left := ha ⟨0,hi⟩
    have right := hb ⟨0,hi⟩
    dsimp only at left right ⊢
    rw [add_first,paths_zero]
    omega
  | succ i ih =>
    have left := ha ⟨i+1,hi⟩
    have right := hb ⟨i+1,hi⟩
    have prev := ih (by omega)
    dsimp only at left right prev ⊢
    rw [add_next,paths_next]
    omega

private theorem bounded_height {a : A → Bus I d} (ha : ∀ i, Bound (a i) L)
    (h : ℕ) (l : List A) (hl : l.length ≤ 2^h) :
    ∀ i : Fin d, (balanced a l i).size+1 ≤ paths h i.val L := by
  induction h generalizing l with
  | zero =>
    match l with
    | [] =>
      intro i
      rw [balanced]
      exact (Nat.add_le_add_right (Nat.zero_le L) 1).trans (paths_leaf ..)
    | [j] =>
      intro i
      rw [balanced]
      exact (Nat.add_le_add_right (ha j i) 1).trans (paths_leaf ..)
    | _ :: _ :: tail => simp at hl
  | succ h ih =>
    match l with
    | [] =>
      intro i
      rw [balanced]
      exact (Nat.add_le_add_right (Nat.zero_le L) 1).trans (paths_leaf ..)
    | [j] =>
      intro i
      rw [balanced]
      exact (Nat.add_le_add_right (ha j i) 1).trans (paths_leaf ..)
    | i :: j :: tail =>
      rw [Nat.pow_succ] at hl
      rw [balanced]
      apply add_paths h
      · apply ih
        rw [List.length_take]
        omega
      · apply ih
        rw [List.length_drop]
        omega

theorem balanced_size {a : A → Bus I d} (ha : ∀ i, Bound (a i) L) (l : List A) :
    Bound (balanced a l) (balancedBound d l.length L) := by
  intro i
  let h := Nat.clog 2 l.length
  have leaf := bounded_height ha h l (Nat.le_pow_clog (by decide) _) i
  apply Nat.le_sub_of_add_le
  exact leaf.trans (Nat.mul_le_mul_right (L+1) (Nat.mul_le_mul_left (2^h)
    (Nat.choose_le_choose h (by omega))))

theorem dot_size {a b : Fin n → Bus I d}
    (ha : ∀ i, Bound (a i) L) (hb : ∀ i, Bound (b i) R) :
    Bound (dot a b) (dotBound d n L R) := by
  have h := balanced_size (fun i => (ha i).mul (hb i)) (List.finRange n)
  rw [List.length_finRange] at h
  exact h

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
