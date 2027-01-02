import ReaderExprBatch
import ReaderLayersIndexed

/-! Select a reversible layer from a live source index. The layer
describes both the resource layout and the emitted instruction fields.
This lets an opcode select both without encoding a variable-width
layer in finite control. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {γ α : Type} {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {d : ℕ} {zero : γ} {a b : Final γ X}

structure Row (input : ∀ n, X n → List Bool) (d : ℕ) (zero : γ) (a : Final γ X) where
  bits : Counter input d (fun n x r => (a n x r).bits)
  gates : Counter input d (fun n x r => (a n x r).gates)
  cells : Counter input d (fun n x r => (a n x r).cells)
  emit : ∀ {s t m : Register X}, Counter input d s → Counter input d t →
    Counter input d m → Indexed input d zero (fun n x r =>
      (a n x r).emit (s n x r) (t n x r) (m n x r))

namespace Row

def batch [Fintype γ] {g : Formula.Gates γ} {f : ∀ n, X n → List ℕ → Formula.Batch γ}
    (rev : γ → γ) (fix : rev zero = zero) (q : Formula.Batch.Reader g input d zero f) :
    Row input d zero (fun n x r => Formula.Batch.layer g (f n x r) rev) :=
  ⟨q.bits rev,q.gates rev,q.count,fun s t m => q.emit rev fix s t m⟩

def empty : Row input d zero (fun _ _ _ => blank) :=
  ⟨Counter.const 0,Counter.const 0,Counter.const 0,fun _ _ _ => Indexed.nil⟩

def congr (q : Row input d zero a) (h : ∀ n x r, r.length = d → a n x r = b n x r) :
    Row input d zero b where
  bits := q.bits.congr (fun n x r hr => congrArg Layer.bits (h n x r hr))
  gates := q.gates.congr (fun n x r hr => congrArg Layer.gates (h n x r hr))
  cells := q.cells.congr (fun n x r hr => congrArg Layer.cells (h n x r hr))
  emit s t m := (q.emit s t m).congr (by intro n x r hr; rw [h n x r hr])

def select [Fintype α] {v : ∀ n, X n → List ℕ → α} (test : Read input d v)
    {arms : α → Final γ X} (branch : ∀ y, Row input d zero (arms y)) :
    Row input d zero (fun n x r => arms (v n x r) n x r) where
  bits := test.branchCounter (body:=fun y n x r => (arms y n x r).bits) (fun y => (branch y).bits)
  gates := test.branchCounter (body:=fun y n x r => (arms y n x r).gates) (fun y => (branch y).gates)
  cells := test.branchCounter (body:=fun y n x r => (arms y n x r).cells) (fun y => (branch y).cells)
  emit {s t m} src dst base := Indexed.select
    (arms:=fun y n x r => (arms y n x r).emit (s n x r) (t n x r) (m n x r)) test
    (fun y => (branch y).emit src dst base)

def choose {v : ∀ n, X n → List ℕ → Bool} (test : Read input d v)
    (q : Row input d zero a) (z : Row input d zero b) :
    Row input d zero (fun n x r => if v n x r then a n x r else b n x r) :=
  select test (arms:=fun y n x r => if y then a n x r else b n x r) (by
    intro y
    cases y
    · exact z
    · exact q)

variable {xs : Stack γ X}

def column (count : Counter input d (fun n x r => (xs n x r).length))
    (field : Layer γ → ℕ) (missing : field blank = 0)
    (value : Counter input (d+2)
      (fun n x r => field (get (xs n x r.tail.tail) (atReg 1 r)))) :
    Column input d 0 (fun n x r => (xs n x r).map field) where
  count := count.congr (by intros; rw [List.length_map])
  cell := ((Counter.const 0).bindCounter value).congr (by
    intro n x r _
    change field (get (xs n x r.tail) (atReg 0 r)) = _
    rw [List.getElem?_map,get]
    cases (xs n x r.tail)[atReg 0 r]? with
    | none => exact missing
    | some => rfl)

def reader (count : Counter input d (fun n x r => (xs n x r).length))
    (row : Row input (d+2) zero (fun n x r => get (xs n x r.tail.tail) (atReg 1 r)))
    (last : Row input d zero a) : Reader input d zero xs a where
  gate := column count Layer.gates rfl row.gates
  room := column count Layer.bits rfl row.bits
  middle := column count Layer.cells rfl row.cells
  lastBits := last.bits
  lastGates := last.gates
  layer s t b := row.emit s t b
  terminal s t b := last.emit s t b

end Row
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers
