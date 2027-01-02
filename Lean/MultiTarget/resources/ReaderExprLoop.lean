import ReaderExprOrder

/-! Both passes are genuine tape loops with variable block lengths. The
caller supplies just the bound and one operand reader with two live
loop registers. At row j they hold the countdown and j respectively. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

variable {γ : Type} (g : Gates γ) {X : ℕ → Type}
    {input : ∀ n, X n → List Bool} {d : ℕ} {zero : γ}
    {f : ∀ n, X n → List ℕ → ℕ} {e : ∀ n, X n → List ℕ → Plan γ}

def rows (bound : ℕ) (body : List ℕ → Plan γ) (r : List ℕ) (i : Fin bound) :=
  body ((bound-1-i.val)::i.val::r)

def Scanned.sumSize (bound : Counter input d f) (body : Scanned input (d+2) zero e) :
    Counter input d (fun n x r => (vector g (rows (f n x r) (e n x) r)).size) :=
  (bound.sum (body.size.add (Counter.const 1))).congr (by
    intro n x r _
    rw [vector_size]
    rfl)

def startPos {k : ∀ n, X n → List ℕ → ℕ}
    (bound : Counter input d f) (body : Scanned input (d+2) zero e) (base : Counter input d k) :
    Counter input (d+2) (fun n x r =>
      k n x (r.drop 2) +
      ((List.ofFn (fun i => stride (rows (f n x (r.drop 2)) (e n x) (r.drop 2) i))).take
       (atReg 1 r)).sum) :=
  let delta := ((Counter.const 3).mul body.size).add (Counter.const 1)
  (base.weakenBy 2).add ((bound.weakenBy 2).prefixSum delta.skipPair
    (Counter.reg ⟨1,by omega⟩))

def Scanned.vector [Fintype γ] (bound : Counter input d f)
    (body : Scanned input (d+2) zero e) :
    Scanned input d zero (fun n x r => Formula.vector g (rows (f n x r) (e n x) r)) where
  size := sumSize g bound body
  generate {p s k} pos cap base :=
    let beginAt := startPos bound body base
    let a := body.root beginAt
    let ends := base.add ((Counter.const 3).mul (sumSize g bound body))
    let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
    let b := (ends.weakenBy 2).sub (((Counter.const 2).mul j).add (Counter.const 2))
    let c := b.add (Counter.const 1)
    let operands := body.generate (widen pos) (cap.weakenBy 2) beginAt
    let combine := readTable (zero:=zero) g (widen pos) a b c (cap.weakenBy 2) (Read.const orTable)
    ((Indexed.loop bound operands).append (Indexed.loop bound combine.reverse).reverse).congr
      (by
        intro n x r _
        rw [vector_run]
        rfl)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
