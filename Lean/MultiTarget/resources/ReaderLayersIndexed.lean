import ReaderLayers
import ReaderLayersColumn

/-! Uniform indexing across a growing stack of layers. There is one
loop over the layer column. No recursive invocation of the compiler or
finite table indexed by the number of layers occurs in the machine. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} {γ : Type} {zero : γ}

namespace Layers

abbrev Register (X : ℕ → Type) := ∀ n, X n → List ℕ → ℕ
abbrev Stack (γ : Type) (X : ℕ → Type) := ∀ n, X n → List ℕ → List (Layer γ)
abbrev Final (γ : Type) (X : ℕ → Type) := ∀ n, X n → List ℕ → Layer γ

structure Metrics (input : ∀ n, X n → Bits) (d : ℕ) (xs : Stack γ X) where
  gate : Column input d 0 (fun n x r => (xs n x r).map Layer.gates)
  room : Column input d 0 (fun n x r => (xs n x r).map Layer.bits)
  middle : Column input d 0 (fun n x r => (xs n x r).map Layer.cells)

variable {xs : Stack γ X} {last : Final γ X}
    {s t b i : Register X}

namespace Metrics

def raised (m : Metrics input d xs) : Metrics input (d+1) (fun n x r => xs n x r.tail) :=
  ⟨m.gate.raised,m.room.raised,m.middle.raised⟩

def size (m : Metrics input d xs) :
    Counter input d (fun n x r => (xs n x r).length) :=
  m.gate.count.congr (by intros;rw [List.length_map])

def span (m : Metrics input d xs) :
    Column input d 0 (fun n x r => (xs n x r).map Layer.span) where
  count := m.size.congr (by intros;rw [List.length_map])
  cell := (m.room.cell.add m.middle.cell).congr (by
    intro n x r _
    simp only [List.getElem?_map]
    cases (xs n x r.tail)[atReg 0 r]? <;> rfl)

def address (m : Metrics input d xs) (base : Counter input d b) (idx : Counter input d i) :
    Counter input d (fun n x r => scratch (xs n x r) (b n x r) (i n x r)) :=
  base.add (m.span.partialSum idx)

def output (m : Metrics input d xs) (base : Counter input d b) (idx : Counter input d i) :
    Counter input d (fun n x r => target (xs n x r) (b n x r) (i n x r)) :=
  ((m.address base idx).add (m.room.fetch idx)).congr (by
    intro n x r _
    simp only [target,get,List.getElem?_map]
    cases (xs n x r)[i n x r]? <;> rfl)

def previous (m : Metrics input d xs) (src : Counter input d s)
    (base : Counter input d b) (idx : Counter input d i) :
    Counter input d (fun n x r => source (xs n x r) (s n x r) (b n x r) (i n x r)) :=
  let sizePrev := m.middle.fetch (idx.sub (Counter.const 1))
  ((Read.lt (Counter.const 0) idx).chooseCounter
    ((m.address base idx).sub sizePrev) src).congr (by
      intro n x r _
      simp only [source,get,List.getElem?_map,decide_eq_true_eq]
      cases (xs n x r)[i n x r - 1]? <;> rfl)

end Metrics

structure Reader (input : ∀ n, X n → Bits) (d : ℕ) (zero : γ)
    (xs : Stack γ X) (last : Final γ X) extends Metrics input d xs where
  lastBits : Counter input d (fun n x r => (last n x r).bits)
  lastGates : Counter input d (fun n x r => (last n x r).gates)
  layer : ∀ {s t b : Register X}, Counter input (d+2) s → Counter input (d+2) t →
    Counter input (d+2) b → Indexed input (d+2) zero (fun n x r =>
      (get (xs n x r.tail.tail) (atReg 1 r)).emit (s n x r) (t n x r) (b n x r))
  terminal : ∀ {s t b : Register X}, Counter input d s → Counter input d t →
    Counter input d b → Indexed input d zero (fun n x r =>
      (last n x r).emit (s n x r) (t n x r) (b n x r))

namespace Reader

variable (a : Reader input d zero xs last)

def bitBudget : Counter input d (fun n x r => bits (xs n x r) (last n x r)) :=
  a.span.total.add a.lastBits

def gateBudget : Counter input d (fun n x r => gates (xs n x r) (last n x r)) :=
  ((Counter.const 2).mul a.gate.total).add a.lastGates

def pass (src : Counter input d s) (base : Counter input d b) :
    Indexed input d zero (fun n x r => forward (xs n x r) (s n x r) (b n x r)) :=
  let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let m := a.raised.raised
  let addr := m.address base.weaken.weaken j
  let out := m.output base.weaken.weaken j
  let prev := m.previous src.weaken.weaken base.weaken.weaken j
  Indexed.loop a.size (a.layer prev out addr)

def endpoint (src : Counter input d s) (dst : Counter input d t) (base : Counter input d b) :
    Indexed input d zero (fun n x r => finish (xs n x r) (last n x r) (s n x r) (t n x r) (b n x r)) :=
  a.terminal (a.previous src base a.size) dst (a.address base a.size)

def compile (inv : γ → γ) (fixZero : inv zero = zero)
    (src : Counter input d s) (dst : Counter input d t) (base : Counter input d b) :
    Indexed input d zero (fun n x r =>
      run inv (last n x r) (s n x r) (t n x r) (b n x r) (xs n x r)) :=
  let front := a.pass src base
  let endLayer := a.endpoint src dst base
  ((front.append endLayer).append (front.reverse.retag inv fixZero)).congr (by
    intro n x r _
    exact (unroll _ _ _ _ _ _).symm)

end Reader
end Layers
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
