import PhysStraight

/-! # Challenge requests use no deferred records

A challenge extends the public issue history on every admissible
reply. Its contribution to the transport height is the maximum of the
continuation heights. A refusal ends the program immediately. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion Figure5MeasuredMulti
open Frodo.KEM (Profile)
open Source
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false in
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}

def simpleOp : Opcode p → Bool
  | .transform | .observe | .decap _ | .submit | .read _ | .swap _ _ => false
  | _ => true

def Simple (xs : List (Opcode p)) : Prop := ∀ op ∈ xs, simpleOp op = true

@[simp] theorem simple_nil : Simple ([] : List (Opcode p)) := by
  simp [Simple]

@[simp] theorem simple_cons {op : Opcode p} {xs : List (Opcode p)} :
    Simple (op :: xs) ↔ simpleOp op = true ∧ Simple xs := by
  simp [Simple]

variable [NeZero u]

theorem simple_height (T : Table p) (xs : List (Source.Opcode p)) (r : Source.Cursors p w u)
    (g : G₁ p) (past : History p u c) (hs : Simple xs) :
    Transport.height (Wire.emit g (Parallel.compile (Source.run T xs r)) past) = 0 := by
  induction xs generalizing r past with
  | nil => rfl
  | cons op xs ih =>
    obtain ⟨ok,h⟩ := simple_cons.mp hs
    rw [Source.run]
    split
    · exact ih _ _ h
    cases op with
    | transform | observe | decap | submit | read | swap => contradiction
    | challenge =>
      rw [Source.step,Parallel.compile,Wire.emit]
      split
      · rw [Transport.height]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => (ih _ _ h).le)
      · rfl
    | load i =>
      rw [Source.step]
      split
      · rw [Parallel.compile,Wire.emit,Transport.height]
        exact ih _ _ h
      · exact ih _ _ h
    | home | target | left | right | user | flipBit | clear =>
      rw [Source.step]
      exact ih _ _ h
    | x | cx | ccx | had | t | tdg | expand =>
      rw [Source.step,Parallel.compile,Wire.emit,Transport.height]
      exact ih _ _ h

end
end Frodo.Security.SeedOnly.UniformGate.Physical
