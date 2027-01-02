import StreamIndex
import Mathlib.Data.List.OfFn
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits}
    {word text : ∀ n, X n → List ℕ → List α} {d : ℕ}


namespace Script
theorem iterations_ofFn (f : List ℕ → List α) (ctx : List ℕ) (i k : ℕ) (g : ℕ → List α)
    (e : ∀ r j, f (r::j::ctx) = g j) :
    iterations f ctx i k = (List.ofFn (fun j : Fin k => g (i+j.val))).flatten := by
  induction k generalizing i with
  | zero => simp [iterations]
  | succ k ih =>
    rw [iterations,e,ih,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have eq : ∀ j : Fin k, i+1+j.val = i+(j.val+1) := by intros;omega
    simp only [eq]

def each {val : ∀ n, X n → List ℕ → ℕ}
    (c : Counter input d val) {g : ∀ n, X n → List ℕ → ℕ → List α}
    (p : Script input (d+2) word)
    (e : ∀ n x ctx r j, word n x (r::j::ctx) = g n x ctx j) :
    Script input d (fun n x ctx =>
      (List.ofFn (fun j : Fin (val n x ctx) => g n x ctx j.val)).flatten) :=
  (forCounter c p).congr (fun n x ctx _ => by
    rw [iterations_ofFn _ _ _ _ _ (e n x ctx)]
    simp only [Nat.zero_add])

end Script
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
