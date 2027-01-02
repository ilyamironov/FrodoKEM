import ReaderFlatten

/-! Summing the prefix of a column only requires its own certified
length and indexed cell. The cutoff is evaluated in the caller's
context and may lie outside the column. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d e : ℕ}
  {v : ∀ n, X n → List ℕ → List ℕ} {f : ∀ n, X n → List ℕ → ℕ}

namespace Column

def raised (a : Column input d e v) :
    Column input (d+1) e (fun n x ctx => v n x ctx.tail) where
  count := a.count.weaken
  cell := (a.cell.skip 1 (by omega)).congr (by
    intro n x r _
    match r with
    | [] | [_] | _::_::_ => rfl)

def fetch (a : Column input d e v) (i : Counter input d f) :
    Counter input d (fun n x ctx => ((v n x ctx)[f n x ctx]?).getD e) :=
  i.bindCounter a.cell

theorem enumerate (xs : List ℕ) (e : ℕ) :
    List.ofFn (fun j : Fin xs.length => (xs[j.val]?).getD e) = xs := by
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.getD_some,List.ofFn_getElem]

def total (a : Column input d e v) :
    Counter input d (fun n x ctx => (v n x ctx).sum) :=
  (a.count.sum a.cell.weaken).congr (by
    intro n x ctx _
    change (List.ofFn (fun j : Fin (v n x ctx).length => ((v n x ctx)[j.val]?).getD e)).sum = _
    rw [enumerate])

def partialSum (a : Column input d e v) (i : Counter input d f) :
    Counter input d (fun n x ctx => ((v n x ctx).take (f n x ctx)).sum) :=
  (a.count.prefixSum a.cell.weaken i).congr (by
    intro n x ctx _
    change ((List.ofFn (fun j : Fin (v n x ctx).length =>
      ((v n x ctx)[j.val]?).getD e)).take (f n x ctx)).sum = _
    rw [enumerate])

end Column
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
