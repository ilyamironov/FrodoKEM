import ReaderObsPrefix
import ReaderObsReindex
import ReaderObsLocate

/-! Indexed access to a flattened family of variable-length blocks.
Count all block ends at or before the requested index, compute the
preceding prefix length, and run the selected reader on the difference.
The outer length, every block length and all indices can depend on
the packet and the original caller registers. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
variable {γ : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f g h : ∀ n, X n → List ℕ → ℕ}

namespace Counter

def skipPair (a : Counter input (d+2) g) :
    Counter input (d+2+2) (fun n x r => g n x (atReg 0 r :: atReg 1 r :: r.drop 4)) :=
  ((a.skip 2 (by omega)).skip 2 (by omega)).congr (by
    intro n x ctx e
    match ctx with
    | _::_::_::_::_ => rfl
    | [] | [_] | [_,_] | [_,_,_] => simp at e)

def rowNumber (bound : Counter input d f) (index : Counter input d h)
    (count : Counter input (d+2) g) :
    Counter input d (fun n x ctx =>
      Flat.row (f n x ctx) (Flat.sizes (g n x) ctx (f n x ctx)) (h n x ctx)) :=
  let stop := (Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩).add (Counter.const 1)
  let last := (bound.weaken.weaken).prefixSum count.skipPair stop
  (bound.sum ((Read.lt index.weaken.weaken last).chooseCounter
    (Counter.const 0) (Counter.const 1))).congr (by
      intro n x ctx _
      simp only [Flat.row,Flat.sizes,List.tail_cons,atReg,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,List.drop_zero,
        decide_eq_true_eq]
      rfl)

end Counter

section Select

variable {i j k : ∀ n, X n → List ℕ → ℕ}

def Counter.selectCell (row : Counter input d j) (left : Counter input d k)
    (offset : Counter input d i) (a : Counter input (d+3) g) :
    Counter input d (fun n x ctx => g n x (i n x ctx::k n x ctx::j n x ctx::ctx)) :=
  row.bindCounter (left.weaken.bindCounter (offset.weaken.weaken.bindCounter a))

def Read.selectCell [Fintype γ] {b : ∀ n, X n → List ℕ → γ} (row : Counter input d j)
    (left : Counter input d k) (offset : Counter input d i) (a : Read input (d+3) b) :
    Read input d (fun n x ctx => b n x (i n x ctx::k n x ctx::j n x ctx::ctx)) :=
  row.bindRead (left.weaken.bindRead (offset.weaken.weaken.bindRead a))

end Select

def Counter.lookup (fallback : ℕ) (bound : Counter input d f) (index : Counter input d h)
    {body : ∀ n, X n → List ℕ → List ℕ}
    (count : Counter input (d+2) (fun n x ctx => (body n x ctx).length))
    (cell : Counter input (d+3) (fun n x r => ((body n x r.tail)[atReg 0 r]?).getD fallback)) :
    Counter input d (fun n x ctx =>
      ((List.ofFn (fun j : Fin (f n x ctx) =>
        body n x ((f n x ctx-1-j.val)::j.val::ctx))).flatten[h n x ctx]?).getD fallback) :=
  let row := bound.rowNumber index count
  let left := (bound.sub (Counter.const 1)).sub row
  let offset := index.sub (bound.prefixSum count row)
  ((Read.lt index (bound.sum count)).chooseCounter
    (row.selectCell left offset cell) (Counter.const fallback)).congr (by
      intro n x ctx _
      simp only [decide_eq_true_eq]
      exact Flat.at_index (body n x) ctx (f n x ctx) (h n x ctx) fallback)

def Read.lookup [Fintype γ] (fallback : γ) (bound : Counter input d f) (index : Counter input d h)
    {body : ∀ n, X n → List ℕ → List γ}
    (count : Counter input (d+2) (fun n x ctx => (body n x ctx).length))
    (cell : Read input (d+3) (fun n x r => ((body n x r.tail)[atReg 0 r]?).getD fallback)) :
    Read input d (fun n x ctx =>
      ((List.ofFn (fun j : Fin (f n x ctx) =>
        body n x ((f n x ctx-1-j.val)::j.val::ctx))).flatten[h n x ctx]?).getD fallback) :=
  let row := bound.rowNumber index count
  let left := (bound.sub (Counter.const 1)).sub row
  let offset := index.sub (bound.prefixSum count row)
  ((Read.lt index (bound.sum count)).chooseRead
    (Read.selectCell row left offset cell) (Read.const fallback)).congr (by
      intro n x ctx _
      simp only [decide_eq_true_eq]
      exact Flat.at_index (body n x) ctx (f n x ctx) (h n x ctx) fallback)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
