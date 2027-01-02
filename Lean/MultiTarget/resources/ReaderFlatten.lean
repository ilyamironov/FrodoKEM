import ReaderStencil
import ReaderObsLookup

/-! A loop may emit zero or many instructions per iteration. The
indexed reader sums the actual lengths and then locates the requested
row using prefix sums. All counters live on the ordinary work tape. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} {γ : Type}
    {f : ∀ n, X n → List ℕ → ℕ}

def across {α : Type} (f : ∀ n, X n → List ℕ → ℕ)
    (v : ∀ n, X n → List ℕ → List α) (n : ℕ) (x : X n) (ctx : List ℕ) :=
  (List.ofFn (fun j : Fin (f n x ctx) =>
    v n x ((f n x ctx-1-j.val)::j.val::ctx))).flatten

theorem bypass {α : Type} (r : List α) :
    r.tail.take 2 ++ r.tail.drop 3 = (r.take 3 ++ r.drop 4).tail := by
  cases r <;> rfl

theorem bypass_head (r : List ℕ) :
    atReg 0 (r.take 3 ++ r.drop 4) = atReg 0 r := by
  cases r <;> rfl

def Column.loop {e : ℕ} {v : ∀ n, X n → List ℕ → List ℕ}
    (bound : Counter input d f) (body : Column input (d+2) e v) :
    Column input d e (across f v) where
  count := (bound.sum body.count).congr (by
    intro n x r _
    simp only [across,List.length_flatten,List.map_ofFn,Function.comp_def])
  cell := (Counter.lookup e bound.weaken pos
    (body:=fun n x r => v n x (r.take 2 ++ r.drop 3)) (body.count.skip 2 (by omega))
    ((body.cell.skip 3 (by omega)).congr (by
      intro n x r _
      rw [bypass_head,bypass]))).congr (by
        intro n x r h
        cases r with
        | nil => simp at h
        | cons i r => rfl)

namespace Indexed
variable {zero : γ} {v : SequenceAt γ X}

def loop (bound : Counter input d f) (body : Indexed input (d+2) zero v) :
    Indexed input d zero (across f v) where
  proj j := (Column.loop bound (body.proj j)).congr (by
    intro n x r _
    simp only [across,List.map_flatten,List.map_ofFn,Function.comp_def])

theorem by_index {α β : Type} (xs : List α) (g : α → List β) (z : α) :
    (List.ofFn (fun j : Fin xs.length => g ((xs[j.val]?).getD z))).flatten = xs.flatMap g := by
  have eq : (List.ofFn (fun j : Fin xs.length => (xs[j.val]?).getD z)) = xs := by
    simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.getD_some,List.ofFn_getElem]
  rw [List.flatMap_def,← congrArg (List.map g) eq,List.map_ofFn]
  rfl

def compile [Fintype γ] (a : Indexed input d zero v) (width : Counter input d f)
    (rule : γ × Bool → List (Stencil γ)) :
    Indexed input d zero (fun n x r => (v n x r).flatMap (expand rule (f n x r))) :=
  (loop a.count (a.expandAt width rule)).congr fun n x r _ =>
    by_index (v n x r) (expand rule (f n x r)) (0,0,0,zero)

end Indexed
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
