import MarkWord

/-! A balanced tree of fixed-width sums. Each nontrivial node splits its
ordered list into halves, so the two subtree sizes differ by at most one. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word

variable {I A : Type} {d n : ℕ}

def balanced (a : A → Bus I d) (l : List A) : Bus I d :=
  match l with
  | [] => const 0
  | [i] => a i
  | i :: j :: tail =>
    let t := i :: j :: tail
    let k := t.length / 2
    add (balanced a (t.take k)) (balanced a (t.drop k))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take,List.length_drop,List.length_cons]; omega

theorem balanced_holds {a : A → Bus I d} {x : I → Bool} {v : A → Fin (2^d)}
    (ha : ∀ i, Holds x (a i) (v i)) (l : List A) :
    Holds x (balanced a l) (l.map v).sum := by
  match l with
  | [] =>
    rw [balanced,List.map_nil,List.sum_nil]
    exact holds_const x _
  | [i] =>
    rw [balanced,List.map_singleton,List.sum_singleton]
    exact ha i
  | i :: j :: tail =>
    let t := i :: j :: tail
    let k := t.length / 2
    have pieces : ((t.take k).map v).sum + ((t.drop k).map v).sum = (t.map v).sum := by
      rw [←List.sum_append,←List.map_append,List.take_append_drop]
    rw [balanced,←pieces]
    exact Holds.add (balanced_holds ha (t.take k)) (balanced_holds ha (t.drop k))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take,List.length_drop,List.length_cons]; omega

def dot (a b : Fin n → Bus I d) : Bus I d :=
  balanced (fun i => mul (a i) (b i)) (List.finRange n)

private theorem fold_sum (f : Fin n → Fin (2^d)) :
    ((List.finRange n).map f).sum = Fin.foldl n (fun s i => s + f i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.sum_append,
      List.map_singleton,List.sum_singleton,Fin.foldl_succ_last,ih]
    rfl

theorem dot_holds {a b : Fin n → Bus I d} {x : I → Bool} {v w : Fin n → Fin (2^d)}
    (ha : ∀ i, Holds x (a i) (v i)) (hb : ∀ i, Holds x (b i) (w i)) :
    Holds x (dot a b) (Fin.foldl n (fun s i => s + v i * w i) 0) := by
  rw [dot,←fold_sum (fun i => v i * w i)]
  exact balanced_holds (fun i => (ha i).mul (hb i)) _

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Word
