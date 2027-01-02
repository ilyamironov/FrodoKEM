import ReaderSequence

/-! Invoke a reader at computed indices. While reading a cell the
address remains the top register. Only the arguments underneath it are
replaced. A single implementation can therefore serve several loops. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} {γ : Type}
    {f g h : ∀ n, X n → List ℕ → ℕ}

namespace Indexed
variable {zero : γ} {v : SequenceAt γ X}

def bindArg (t : Counter input d f) (a : Indexed input (d+1) zero v) :
    Indexed input d zero (fun n x r => v n x (f n x r::r)) where
  proj j := {
    count := t.bindCounter (a.proj j).count
    cell := (t.weaken.bindCounter
      ((Counter.reg ⟨1,by omega⟩).bindCounter ((a.proj j).cell.skip 2 (by omega)))).congr (by
        intro n x r e
        cases r with
        | nil => simp at e
        | cons i r => rfl) }

def extend (a : Indexed input d zero v) (m : ℕ) :
    Indexed input (m+d) zero (fun n x r => v n x (r.take d)) := by
  rw [Nat.add_comm m d]
  refine ⟨fun j => ⟨(a.proj j).count.extend m,?_⟩⟩
  rw [show d+m+1 = d+1+m by omega]
  exact ((a.proj j).cell.extend m).congr (by
    intro n x r e
    cases r with
    | nil => simp at e; omega
    | cons i r => rfl)

def invoke (a : Indexed input 1 zero v) (t : Counter input d f) :
    Indexed input d zero (fun n x r => v n x [f n x r]) :=
  bindArg t (a.extend d)

def invoke3 (a : Indexed input 3 zero v)
    (s : Counter input d f) (t : Counter input d g) (u : Counter input d h) :
    Indexed input d zero (fun n x r => v n x [f n x r,g n x r,h n x r]) :=
  bindArg u (bindArg t.weaken (bindArg s.weaken.weaken (a.extend d)))

end Indexed
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
