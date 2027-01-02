import SlimFetchStatesRank
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7400
variable {γ β : Type}

namespace Box
/-- A cell can be blank, true or false. Charge all three branches. -/
theorem states_cell (a : Box Bool Cell) (b : Cell → Box Bool γ) :
    (a.bind b).states =
      a.states + ((b none).states + ((b (some true)).states + (b (some false)).states)) := by
  rw [states_bind,Fintype.sum_option,Fintype.sum_bool]

private theorem finish_states [Fintype γ] (a : Box Bool γ) (f : γ → β) :
    (a.bind fun i => done (f i)).states = a.states + Fintype.card γ := by
  simp [states_bind]

def stopStates := (pull (α:=Bool) 0).states+2
def marksStates (m : ℕ) :=
  stopStates + m*((pop (α:=Bool) 0).states+2*stopStates+m)

private theorem marks_le (m b : ℕ) (h : m ≤ b) :
    (readMarks (α:=Bool) m).states ≤
      stopStates + m*((pop (α:=Bool) 0).states+2*stopStates+b) := by
  induction m with
  | zero => rw [readMarks,finish_states,Fintype.card_bool,zero_mul,add_zero];exact le_rfl
  | succ m ih =>
    have ih' := ih (by omega)
    rw [readMarks,states_cell]
    simp only [reduceCtorEq,ite_true,ite_false,Bool.false_eq_true,Option.some.injEq,
      finish_states,Fintype.card_bool,Fintype.card_fin]
    rw [Nat.succ_mul m]
    unfold stopStates at *
    omega

theorem readMarks_le (m : ℕ) : (readMarks (α:=Bool) m).states ≤ marksStates m :=
  marks_le m m le_rfl

def decodeStates (m : ℕ) :=
  (pop (α:=Bool) 0).states + 2*((erase (α:=Bool)).states+1) + (marksStates m + (m+1))

theorem decodeMarks_le [Fintype β] :
    (decodeMarks (α:=Bool) (β:=β)).states ≤ decodeStates (Fintype.card β) := by
  rw [decodeMarks,states_cell]
  simp only [reduceCtorEq,ite_true,ite_false,Bool.true_eq_false,Option.some.injEq,
    finish_states,Fintype.card_unit,Fintype.card_fin]
  have h := readMarks_le (Fintype.card β)
  unfold decodeStates
  omega

theorem many_table (j n : ℕ) :
    (many (α:=Bool) j n).states = n*(push (α:=Bool) j true).states + 1 := by
  induction n with
  | zero => rw [many,states_done,zero_mul,zero_add]
  | succ n ih => rw [many,states_seq,ih,Nat.succ_mul];omega

def selectStates (m : ℕ) :=
  (pop (α:=Bool) 4).states + 1 + (push (α:=Bool) 4 false).states +
    (m*(push (α:=Bool) 4 true).states+1+(push (α:=Bool) 4 false).states)

theorem select_le [Fintype β] (b : β) :
    (select (α:=Bool) b).states ≤ selectStates (Fintype.card β) := by
  rw [select,states_cell]
  simp only [states_done,states_seq,many_table]
  have h := Nat.mul_le_mul_right (push (α:=Bool) 4 true).states
    (show rank b ≤ Fintype.card β from (Fintype.equivFin β b).isLt.le)
  unfold selectStates
  omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
