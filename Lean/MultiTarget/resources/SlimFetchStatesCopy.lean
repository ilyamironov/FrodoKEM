import SlimFetchStatesDecode
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7400
variable {γ β : Type}

namespace Box

/-! Charge all nine pairs of head symbols at each source state,
including the halt instruction, both simulated tape moves and the
finite control used to retain the selected letter. -/
def stepStates (letters : ℕ) :=
  travelCap 0 + 3 * (travelCap 2 + 3 * (selectStates letters + 2))

def simStates (source letters : ℕ) :=
  (source+1)*9*stepStates letters + (clear (α:=Bool) 4).states

def prefixStates (users s : ℕ) :=
  2*(add (α:=Bool) 0 false).states + sizeCap users s +
  ((loop (α:=Bool) delimiterStep ()).states +
    ((loop (α:=Bool) consumeStep ()).states +
      ((recover (α:=Bool)).states + (loop (α:=Bool) convertStep ()).states)))

def copyStates (users s source letters : ℕ) :=
  prefixStates users s + ((prepare (α:=Bool)).states + 3*simStates source letters)

theorem copyPrefix_le (users : Machine Bool) (s : ℕ) :
    (copyPrefix (α:=Bool) users s).states ≤ prefixStates users.states s := by
  simp only [copyPrefix,states_seq,prefixStates]
  have h := findSize_le users s
  omega

variable [Fintype β] (m : Machine β)

theorem dispatch_select_le (h : Heads m.states) :
    (dispatch m (select (α:=Bool)) h).states ≤ stepStates (Fintype.card β) := by
  rcases h with ⟨_|j,a,b⟩
  · rw [dispatch,states_done]
    unfold stepStates; omega
  rw [dispatch,states_bind]
  have h3 : Fintype.card Cell = 3 := by decide
  unfold stepStates
  apply Nat.add_le_add (travel_le 0 a _)
  rw [← h3]
  apply sum_le
  intro x
  rw [states_bind]
  apply Nat.add_le_add (travel_le 2 _ _)
  apply sum_le
  intro y
  rw [states_seq,states_done]
  cases (m.delta j a b).emit with
  | none => rw [signal,states_done];omega
  | some v => rw [signal];have := select_le v;omega

theorem execute_select_le (h : Cell) :
    (execute m (select (α:=Bool)) h).states ≤ simStates m.states (Fintype.card β) := by
  have h9 : Fintype.card (Heads m.states) = (m.states+1)*9 := by
    simp only [Heads,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
  rw [execute,states_seq,sim,states_loop,simStates,← h9]
  exact Nat.add_le_add_right (sum_le _ _ (dispatch_select_le m)) _

theorem copyRun_select_le (users : Machine Bool) (s : ℕ) :
    (copyRun users s m (select (α:=Bool))).states ≤
      copyStates users.states s m.states (Fintype.card β) := by
  have h3 : Fintype.card Cell = 3 := by decide
  rw [copyRun,states_seq,states_bind,copyStates,← h3]
  exact Nat.add_le_add (copyPrefix_le users s)
    (Nat.add_le_add_left (sum_le _ _ (execute_select_le m)) _)

end Box

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
