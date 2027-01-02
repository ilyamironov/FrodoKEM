import StreamSelect

/-! Decode a finite rank with a bounded control table and restore all
caller registers, including when the requested opcode is absent. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def readRank : (m : ℕ) → Box α (Fin (m+1))
  | 0 => (pull 0).bind fun _ => done 0
  | m+1 => (pop 0).bind fun u =>
    if u.isSome then (readRank m).bind fun x => done x.succ
    else (pull 0).bind fun _ => done 0

def rankCost (B : ℕ) := 1000*(B+1)

theorem readRank_ok (a : Tape) (n m B : ℕ) (r : Bits) (h : n ≤ m) (le : m+r.length ≤ B) :
    (readRank m (α:=α)).OK a (frame [] (marks n) r) ⟨n,Nat.lt_succ_of_le h⟩
      a (home [] r) [] ((m+1)*rankCost B) := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [show (0+1)*rankCost B = rankCost B by simp,readRank]
    exact chain (pull_ok a [] r false) (done_ok _ _ _) (by simp [cost,rankCost,bank];omega)
  | succ m ih =>
    rw [readRank,Nat.succ_mul]
    cases n with
    | zero =>
      refine chain (pop_ok a [] [] r) (first (pull_ok a [] r false) (done_ok _ _ _)) ?_
      simp only [bound,cost,show bank [] = [] from rfl,List.length_nil,rankCost]
      omega
    | succ n =>
      refine chain (pop_ok a [] (true::marks n) r)
        (first (ih n (by omega) (by omega)) (done_ok _ _ _)) ?_
      simp only [bound,show bank [] = [] from rfl,List.length_nil,List.length_cons,marks_len,rankCost]
      omega

variable [Fintype β]
def unrank (x : Fin (Fintype.card β+1)) : Option β :=
  if h : x.val < Fintype.card β then some ((Fintype.equivFin β).symm ⟨x.val,h⟩) else none

def decode : Box α (Option β) :=
  (pop 0).bind fun u =>
    if u = some false then (readRank (Fintype.card β)).bind fun x => done (unrank x)
    else erase.bind fun _ => done none

def decodeCost (B : ℕ) := 3000*(B+1)*(B+1)

theorem decode_ok (a : Tape) (k B : ℕ) (xs : List β) (r : Bits)
    (le : 2*(k+Fintype.card β)+1+r.length ≤ B) :
    (decode (α:=α)).OK a (frame [] (record k xs) r) xs.reverse[k]? a (home [] r) [] (decodeCost B) := by
  have sq : B+1 ≤ (B+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
  have g := Nat.mul_le_mul_right (1000*(B+1)) (show Fintype.card β+1 ≤ B+1 by omega)
  rw [Nat.mul_left_comm (B+1)] at g
  unfold record decode
  cases e : xs.reverse[k]? with
  | some b =>
    have h : rank b ≤ Fintype.card β := (Fintype.equivFin β b).isLt.le
    have eq : unrank (β:=β) ⟨rank b,Nat.lt_succ_of_le h⟩ = some b := by
      unfold unrank
      rw [dite_eq_left (show rank b < Fintype.card β from (Fintype.equivFin β b).isLt)]
      exact congrArg some ((Fintype.equivFin β).symm_apply_apply b)
    apply chain (pop_ok a [] (false::marks (rank b)) r)
    · apply first (readRank_ok a _ _ B r h (by omega))
      rw [eq]
      exact done_ok _ _ _
    · simp only [bound,rankCost,show bank [] = [] from rfl,List.length_nil,List.length_cons,
        marks_len,decodeCost,Nat.mul_assoc]
      omega
  | none =>
    have h (j : ℕ) (hj : j ≤ k) :
        ((pop 0).bind fun u => if u = some false then
          (readRank (Fintype.card β)).bind fun x => done (unrank x)
        else erase.bind fun _ => done none : Box α (Option β)).OK a (frame [] (marks j) r)
          none a (home [] r) [] (decodeCost B) := by
      have t := erase_ok (α:=α) a (marks j).tail r B (by simp;omega)
      have v := Nat.mul_le_mul_right (50*(B+1)) (show (marks j).tail.length+1 ≤ B+1 by simp;omega)
      rw [Nat.mul_left_comm (B+1)] at v
      apply chain (pop_ok a [] (marks j) r)
      · rw [ite_eq_right (show (marks j).head? ≠ some false by cases j <;> simp [marks,List.replicate_succ])]
        exact first t (done_ok _ _ _)
      · simp only [bound,show bank [] = [] from rfl,List.length_nil,marks_len,decodeCost,Nat.mul_assoc]
        omega
    exact h _ (Nat.sub_le _ _)

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
