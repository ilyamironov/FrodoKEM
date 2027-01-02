import ReaderObsPrefix
import ReaderObsReindex

/-! Direct addressing of a growing list of unary fields. The head
register gives the position. A missing cell, including in an empty
or reversed list, always returns the column's chosen default. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7500
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}

structure Column (input : ∀ n, X n → Bits) (d missing : ℕ)
    (v : ∀ n, X n → List ℕ → List ℕ) where
  count : Counter input d (fun n x r => (v n x r).length)
  cell : Counter input (d+1) (fun n x r => ((v n x r.tail)[atReg 0 r]?).getD missing)

namespace Column
variable {e : ℕ} {v w : ∀ n, X n → List ℕ → List ℕ}

def congr (a : Column input d e v)
    (eq : ∀ n x r, r.length = d → v n x r = w n x r) : Column input d e w where
  count := a.count.congr fun n x r h => congrArg List.length (eq n x r h)
  cell := a.cell.congr (by
    intro n x r h
    rw [eq n x r.tail (by simp [h])])

def nil : Column input d e (fun _ _ _ => []) where
  count := Counter.const 0
  cell := (Counter.const e).congr (by intros; simp)

def pos : Counter input (d+1) (fun _ _ r => atReg 0 r) := Counter.reg ⟨0,by omega⟩

def single {f : ∀ n, X n → List ℕ → ℕ} (a : Counter input d f) :
    Column input d e (fun n x r => [f n x r]) where
  count := Counter.const 1
  cell := ((Read.lt pos (Counter.const 1)).chooseCounter a.weaken (Counter.const e)).congr (by
    intro n x r _
    cases h : atReg 0 r <;> simp)

def append (a : Column input d e v) (b : Column input d e w) :
    Column input d e (fun n x r => v n x r ++ w n x r) where
  count := (a.count.add b.count).congr (by intros; rw [List.length_append])
  cell :=
    let next := b.cell.reindex (pos.sub a.count.weaken)
    ((Read.lt pos a.count.weaken).chooseCounter a.cell next).congr (by
      intro n x r _
      change (if decide (atReg 0 r < (v n x r.tail).length) then _ else
        ((w n x r.tail)[atReg 0 r - (v n x r.tail).length]?).getD e) = _
      by_cases h : atReg 0 r < (v n x r.tail).length
      · rw [List.getElem?_append_left h]
        simp [h]
      · rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
        simp [h])

def reverse (a : Column input d e v) :
    Column input d e (fun n x r => (v n x r).reverse) where
  count := a.count.congr (by intros; rw [List.length_reverse])
  cell :=
    let swapped := a.cell.reindex ((a.count.weaken.sub (Counter.const 1)).sub pos)
    ((Read.lt pos a.count.weaken).chooseCounter swapped (Counter.const e)).congr (by
      intro n x r _
      change (if decide (atReg 0 r < (v n x r.tail).length) then
        ((v n x r.tail)[(v n x r.tail).length - 1 - atReg 0 r]?).getD e else e) = _
      by_cases h : atReg 0 r < (v n x r.tail).length
      · rw [List.getElem?_reverse h]
        simp [h]
      · rw [List.getElem?_eq_none (l:=(v n x r.tail).reverse) (by rw [List.length_reverse]; omega)]
        simp [h])

def choose {t : ∀ n, X n → List ℕ → Bool} (test : Read input d t)
    (a : Column input d e v) (b : Column input d e w) :
    Column input d e (fun n x r => if t n x r then v n x r else w n x r) where
  count := (test.chooseCounter a.count b.count).congr (by
    intro n x r _
    cases t n x r <;> rfl)
  cell := (test.weaken.chooseCounter a.cell b.cell).congr (by
    intro n x r _
    cases t n x r.tail <;> rfl)

end Column
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
