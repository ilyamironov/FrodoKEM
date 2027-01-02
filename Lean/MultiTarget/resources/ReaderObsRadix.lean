import ReaderObsDivision
import Mathlib.Logic.Equiv.Fin.Basic

/-! A pair of variable radices. The second digit varies fastest, in
the exact order used by finProdFinEquiv. Invalid addresses and zero
radices are detected before either digit is requested. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {u v f : ∀ n, X n → List ℕ → ℕ}

def pairDigits (m k i : ℕ) : Option (Fin m × Fin k) :=
  if h : i < m*k then some (finProdFinEquiv.symm ⟨i,h⟩) else none

theorem pairDigits_valid {m k : ℕ} (x : Fin m) (y : Fin k) :
    pairDigits m k (y.val+k*x.val) = some (x,y) := by
  let i := finProdFinEquiv (x,y)
  change pairDigits m k i.val = _
  rw [pairDigits,dite_eq_left i.isLt]
  exact congrArg some (finProdFinEquiv.symm_apply_apply (x,y))

theorem pairDigits_invalid {m k i : ℕ} (h : m*k ≤ i) : pairDigits m k i = none := by
  rw [pairDigits,dite_eq_right (Nat.not_lt.mpr h)]

theorem pairDigits_present (m k i : ℕ) :
    decide (i < m*k) = (pairDigits m k i).isSome := by
  unfold pairDigits
  split <;> simp_all

theorem pairDigits_first (m k i : ℕ) :
    (if decide (i < m*k) then i / k else 0) =
      ((pairDigits m k i).map (fun z => z.1.val)).getD 0 := by
  by_cases e : i < m*k <;> simp [pairDigits,e]

theorem pairDigits_second (m k i : ℕ) :
    (if decide (i < m*k) then i % k else 0) =
      ((pairDigits m k i).map (fun z => z.2.val)).getD 0 := by
  by_cases e : i < m*k <;> simp [pairDigits,e]

structure PairReader (input : ∀ n, X n → Bits) (d : ℕ)
    (u v f : ∀ n, X n → List ℕ → ℕ) where
  valid : Read input d (fun n x r => (pairDigits (u n x r) (v n x r) (f n x r)).isSome)
  first : Counter input d (fun n x r =>
    ((pairDigits (u n x r) (v n x r) (f n x r)).map (fun z => z.1.val)).getD 0)
  second : Counter input d (fun n x r =>
    ((pairDigits (u n x r) (v n x r) (f n x r)).map (fun z => z.2.val)).getD 0)

def Counter.splitPair (index : Counter input d f) (left : Counter input d u)
    (right : Counter input d v) : PairReader input d u v f :=
  let test := Read.lt index (left.mul right)
  ⟨test.congr (fun _ _ _ _ => pairDigits_present _ _ _),
    (test.chooseCounter (index.div right) (Counter.const 0)).congr
      (fun _ _ _ _ => pairDigits_first _ _ _),
    (test.chooseCounter (index.mod right) (Counter.const 0)).congr
      (fun _ _ _ _ => pairDigits_second _ _ _)⟩

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
