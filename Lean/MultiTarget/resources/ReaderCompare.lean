import ReaderRanked

namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
noncomputable section
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
  {k l : ∀ n, X n → List ℕ → ℕ}

def Read.same (a : Counter input d k) (b : Counter input d l) :
    Read input d (fun n x r => decide (k n x r = l n x r)) :=
  (((Read.lt a b).pair (Read.lt b a)).map (fun v => !(v.1 || v.2))).congr (by
    intro n x r _
    apply Bool.eq_iff_iff.mpr
    simp
    omega)

def Counter.minimum (a : Counter input d k) (b : Counter input d l) :
    Counter input d (fun n x r => min (k n x r) (l n x r)) :=
  ((Read.lt a b).chooseCounter a b).congr (by
    intro n x r _
    by_cases h : k n x r < l n x r
    · simp [h,min_eq_left h.le]
    · simp [h,min_eq_right (Nat.le_of_not_gt h)])

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
