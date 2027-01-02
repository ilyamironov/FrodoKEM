import LaneFixed

/-! Choose the fixed circuit for the smaller of a public counter and a
    profile constant. Only public control flow is used by this script. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Fixed
open Frodo Simulation UniformCircuit UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 350000
variable {X : ℕ → Type} {input : ∀ i, X i → List Bool} {d : ℕ}
    {v : ∀ i, X i → List ℕ → ℕ} {f : ℕ → ∀ i, X i → List ℕ → List Bool}

def select (L : ℕ) (c : Counter input d v) (sc : ∀ k, Script input d (f k)) :
    Script input d (fun i x r => f (min (v i x r) L) i x r) := by
  induction L with
  | zero =>
    exact (sc 0).congr (by intros; simp)
  | succ L prev =>
    let run := (Read.lt (Counter.const L) c).branch
      (body:=fun b i x r => f (if b then L+1 else min (v i x r) L) i x r)
      (fun b => by cases b; exact prev; exact sc (L+1))
    apply run.congr
    intro i x r _
    congr 1
    split <;> simp_all only [decide_eq_true_eq] <;> omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Fixed
