import PhysHeight
import PhysChallenge

/-! # Challenge capacity for the public transcript decoder

The total number of requests bounds the number made to any one user.
This sufficient condition can be checked before inspecting the replies. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5MeasuredMulti Games
open Frodo.KEM (Profile)
open Source
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 7000
variable {p : Profile} {u c w : ℕ}

def demand : List (Opcode p) → ℕ
  | [] => 0
  | .challenge :: xs => demand xs + 1
  | _ :: xs => demand xs

theorem demand_tail (op : Opcode p) (xs : List (Opcode p)) :
    demand xs ≤ demand (op :: xs) := by
  cases op <;> simp [demand]

variable [NeZero u]

private theorem next_success (r : Cursors p w u) (op : Opcode p)
    (ok : simpleOp op = true) (other : op ≠ .challenge) :
    ∃ a s, Translate.next r op = some (a,s) := by
  cases op <;> try contradiction
  all_goals rw [Translate.next]
  all_goals try exact ⟨_,_,rfl⟩
  split <;> exact ⟨_,_,rfl⟩

theorem replies_success (v : GHS5.Slot u c → Source.Cipher p × Field p)
    (xs : List (Opcode p)) (r : Cursors p w u) (past : History p u c)
    (hs : Simple xs) (room : ∀ j, (past.entries j).length + demand xs ≤ c) :
    ∃ ys i, replies v xs r past = some (ys,i) := by
  induction xs generalizing r past with
  | nil => exact ⟨_,_,rfl⟩
  | cons op xs ih =>
    obtain ⟨ok,h⟩ := simple_cons.mp hs
    have room' (j : Fin u) : (past.entries j).length + demand xs ≤ c :=
      (Nat.add_le_add_left (demand_tail op xs) _).trans (room j)
    rw [replies.eq_def]
    simp only
    split
    · exact ih _ _ h room'
    split
    · simp only [demand] at room
      have fresh : (past.entries r.user).length < c := by
        have := room r.user
        omega
      rw [dite_eq_left fresh]
      apply ih _ _ h
      intro j
      by_cases same : j = r.user
      · subst j
        rw [Hist.record_self,List.length_cons]
        have := room r.user
        omega
      · rw [Hist.record_other _ _ _ _ _ same]
        exact room' j
    · rename_i other
      obtain ⟨a,s,next⟩ := next_success r _ ok other
      obtain ⟨ys,i,tail⟩ := ih s past h room'
      exact ⟨a.toList ++ ys,i,by simp [next,tail]⟩

theorem replies_success_empty (v : GHS5.Slot u c → Source.Cipher p × Field p)
    (xs : List (Opcode p)) (w : ℕ) (hs : Simple xs) (room : demand xs ≤ c) :
    ∃ ys i, replies v xs (Source.start p w u) Hist.empty = some (ys,i) :=
  replies_success v xs _ _ hs (by intro j; simpa [Hist.empty] using room)

end
end Frodo.Security.SeedOnly.UniformGate.Physical
