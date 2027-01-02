import ReaderExprLoop
import ReaderLayers

/-! A layer evaluates a growing number of formulas, each into its own
destination, reusing the same temporary interval. The layer budget sums
the exact expression sizes while instruction lookup uses emitted lengths. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {γ : Type} (g : Gates γ)

def bank (base dst size i : ℕ) := if i < 3*size+2 then base+i else dst

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {s t b : ∀ n, X n → List ℕ → ℕ} {zero : γ} {e : ∀ n, X n → List ℕ → Plan γ}

def Scanned.bank (a : Scanned input d zero e) (base : Counter input d b)
    (dst : Counter input d t) :
    Scratch input d (fun n x r => Formula.bank (b n x r) (t n x r) (e n x r).size) :=
  let i := Column.pos (input:=input) (d:=d)
  let edge := ((Counter.const 3).mul a.size).add (Counter.const 2)
  ((Read.lt i edge.weaken).chooseCounter (base.weaken.add i) dst.weaken).congr
    (by intros; simp only [decide_eq_true_eq,Formula.bank])

structure Batch (γ : Type) where
  count : ℕ
  expr : ℕ → Fin count → Plan γ
  dest : ℕ → Fin count → ℕ

namespace Batch

def cost (a : Batch γ) := (List.ofFn fun i => 2*(a.expr 0 i).size+1).sum

def layer (a : Batch γ) (rev : γ → γ) : Layers.Layer γ where
  gates := 78*a.cost
  bits := 3*a.cost+2
  cells := a.count
  emit src dst base := (List.ofFn fun j : Fin a.count =>
    let e := a.expr src j
    let out := a.dest dst j
    finish g rev e (bank base out e.size) out).flatten

def operand (a : Batch γ) (src i : ℕ) :=
  if h : i < a.count then a.expr src ⟨i,h⟩ else bit g false

def output (a : Batch γ) (dst i : ℕ) :=
  if h : i < a.count then a.dest dst ⟨i,h⟩ else 0

theorem operand_at (a : Batch γ) (src : ℕ) (j : Fin a.count) :
    operand g a src j.val = a.expr src j := dite_eq_left j.isLt

theorem output_at (a : Batch γ) (dst : ℕ) (j : Fin a.count) :
    output a dst j.val = a.dest dst j := dite_eq_left j.isLt

structure Reader (g : Gates γ) (input : ∀ n, X n → List Bool) (d : ℕ) (zero : γ)
    (a : ∀ n, X n → List ℕ → Batch γ) where
  count : Counter input d (fun n x r => (a n x r).count)
  expr : ∀ {s : ∀ n, X n → List ℕ → ℕ}, Counter input (d+2) s →
    Scanned input (d+2) zero (fun n x r =>
      operand g (a n x (r.drop 2)) (s n x r) (atReg 1 r))
  dest : ∀ {t : ∀ n, X n → List ℕ → ℕ}, Counter input (d+2) t →
    Counter input (d+2) (fun n x r =>
      output (a n x (r.drop 2)) (t n x r) (atReg 1 r))

variable {g} {a : ∀ n, X n → List ℕ → Batch γ}

def Reader.cost (read : Reader g input d zero a) :
    Counter input d (fun n x r => (a n x r).cost) :=
  let sizes := (read.expr (Counter.const 0)).size
  (read.count.sum (((Counter.const 2).mul sizes).add (Counter.const 1))).congr (by
    intro n x r _
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext j
    exact congrArg (fun v => 2*v.size+1) (operand_at g (a n x r) 0 j))

def Reader.bits (read : Reader g input d zero a) (rev : γ → γ) :
    Counter input d (fun n x r => (layer g (a n x r) rev).bits) :=
  ((Counter.const 3).mul read.cost).add (Counter.const 2)

def Reader.gates (read : Reader g input d zero a) (rev : γ → γ) :
    Counter input d (fun n x r => (layer g (a n x r) rev).gates) :=
  (Counter.const 78).mul read.cost

def Reader.emit [Fintype γ] (read : Reader g input d zero a)
    (rev : γ → γ) (hre : rev zero = zero)
    (src : Counter input d s) (dst : Counter input d t) (base : Counter input d b) :
    Indexed input d zero (fun n x r =>
      (layer g (a n x r) rev).emit (s n x r) (t n x r) (b n x r)) :=
  let row := read.expr (src.weakenBy 2)
  let out := read.dest (dst.weakenBy 2)
  let temp := row.bank (base.weakenBy 2) out
  (Indexed.loop read.count (row.finish g temp out rev hre)).congr (by
    intro n x r _
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact congrArg₂ (fun e z => finish g rev e (bank (b n x r) z e.size) z)
      (operand_at g (a n x r) (s n x r) j) (output_at (a n x r) (t n x r) j))

end Batch
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
