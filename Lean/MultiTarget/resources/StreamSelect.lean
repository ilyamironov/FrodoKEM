import StreamIndex

/-! Streaming lookup without putting opcodes on the binary tape.
The top register first contains the number of opcodes still to be
skipped. At the selected position it becomes a tagged finite rank. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


variable [Fintype β]

def rank (b : β) : ℕ := (Fintype.equivFin β b).val

def record (k : ℕ) (xs : List β) : Bits :=
  match xs.reverse[k]? with
  | some b => false::marks (rank b)
  | none => marks (k-xs.length)

theorem record_length (k : ℕ) (xs : List β) :
    (record k xs).length ≤ k+Fintype.card β := by
  unfold record
  split
  · rename_i b _
    have h : rank b < Fintype.card β := (Fintype.equivFin β b).isLt
    rw [List.length_cons,marks_len];omega
  · rw [marks_len];omega

theorem record_next (k : ℕ) (xs : List β) (b : β) :
    record k (b::xs) =
      match record k xs with
      | [] => false::marks (rank b)
      | true::l => l
      | false::l => false::l := by
  unfold record
  rw [List.reverse_cons,List.length_cons]
  by_cases h : k < xs.length
  · rw [List.getElem?_append_left (by rw [List.length_reverse];exact h)]
    have v : k < xs.reverse.length := by simpa using h
    rw [List.getElem?_eq_getElem v]
  · rw [List.getElem?_append_right (by rw [List.length_reverse];omega),
        List.getElem?_eq_none (show xs.reverse.length ≤ k by simpa using Nat.le_of_not_gt h),
        List.length_reverse]
    by_cases e : k = xs.length
    · subst k;rw [Nat.sub_self]; rfl
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show xs.length+1 ≤ k by omega)
      rw [show k-xs.length=j+1 by omega,show k-(xs.length+1)=j by omega]
      have a : [b][j+1]? = none := List.getElem?_eq_none (by simp)
      rw [a];rfl

def select (b : β) : Box α Unit :=
  (pop 4).bind fun u => match u with
    | some true => done ()
    | some false => push 4 false
    | none => (many 4 (rank b)).bind fun _ => push 4 false

theorem select_ok (a : Tape) (b : β) (k B : ℕ) (xs : List β) (p : List Bits) (r : Bits)
    (ep : p.length = 4) (hp : (bank p).length ≤ 4*B) (le : k+Fintype.card β+r.length ≤ B) :
    (select b (α:=α)).OK a (frame p (record k xs) r) () a (frame p (record k (b::xs)) r) []
      (10000*(2*B+1)^2) := by
  have v := record_length k xs
  have h : rank b < Fintype.card β := (Fintype.equivFin β b).isLt
  have bx : 2*B+1 ≤ (2*B+1)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  rw [record_next,select,← ep]
  generalize e : record k xs = l at v ⊢
  cases l with
  | nil =>
    have g := many_ok (α:=α) a p 0 (rank b) (6*B+4) r (by omega)
    rw [zero_add] at g
    refine chain (pop_ok a p [] r) (first g (push_ok a p (marks (rank b)) r false)) ?_
    have t := Nat.mul_le_mul (show rank b ≤ 2*B+1 by omega)
      (show 100*(6*B+4+1) ≤ 1000*(2*B+1) by omega)
    rw [Nat.mul_left_comm (2*B+1),← pow_two] at t
    simp only [bound,marks_len,List.length_nil];omega
  | cons x q =>
    cases x
    · refine chain (pop_ok a p (false::q) r) (push_ok a p q r false) ?_
      simp only [bound,List.length_cons] at *
      omega
    · refine chain (pop_ok a p (true::q) r) (done_ok _ _ _) ?_
      simp only [bound,List.length_cons] at *
      omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
