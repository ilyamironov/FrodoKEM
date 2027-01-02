import ReaderGuardStack
import ReaderExpr
import ReaderLayersDynamic

/-! Numeric layer layout of both adaptive devices. A step guard has
the extra clock wires, while a test uses the same cursor transition
and ends with the detector. All record widths use actual suffix lengths. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit Control.Structural
open Source.Adaptive.Readout Hardware
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {I J : Type} [Fintype J] [Rank J]
    {u c w q n : ℕ} [NeZero u]

def row (a : Streaming.Formula.Batch (Token p)) :=
  Streaming.Formula.Batch.layer (formulaGates p) a reverseTag

def normal (p : Profile) [Fintype I] [Rank I] (F : J → Expr I) :=
  singleBatch p F Device.consecutive Device.consecutive

def front (w q : ℕ) (z : Packet p u c) :=
  singleBatch p (Stage.prepareFormula (w:=w) (H:=2*q) z (Stage.blank p))
    (fun _ => LayerMount.src p w q) Device.consecutive

def predicate (p : Profile) (w u q j : ℕ) (v : Pulse.Output p w u) :=
  decide (keyOf q v = chooseAt p w u q j)

def start (p : Profile) (w u c q : ℕ) [NeZero u] (r : Request) (k : ℕ) :
    Streaming.Formula.Batch (Token p) :=
  match r with
  | .step A i _ =>
      normal p (Pulse.start (b:=4*q) (n:=2*q) (u:=u) (c:=c) (k:=k) (Stage.empty p w) A i)
  | .test i => normal p (prepare (u:=u) (c:=c) (n:=2*q) (k:=k) (Stage.empty p w) i)

def step (p : Profile) (w u c q : ℕ) [NeZero u] (r : Request) (k : ℕ)
    (op : Source.Opcode p) : Streaming.Formula.Batch (Token p) :=
  match r with
  | .step _ _ j =>
      normal p (Pulse.layer (b:=4*q) (c:=c) (k:=k) (predicate p w u q j) op)
  | .test _ => normal p (sendBit (w:=w) (u:=u) (c:=c) (k:=k) op)

def last (p : Profile) (w u c q : ℕ) [NeZero u] (r : Request) :
    Streaming.Formula.Batch (Token p) :=
  match r with
  | .step _ _ j => normal p (Pulse.finalGate (predicate p w u q j) c (4*q))
  | .test _ => normal p (fun _ : Unit => terminal p w u c)

def order (p : Profile) (w u c q : ℕ) [NeZero u] (r : Request) :=
  fun k op => row (step p w u c q r k op)

def stack (w q : ℕ) (z : Packet p u c) (r : Request) (ops : List (Source.Opcode p)) :=
  Layers.program (row (front w q z)) (row (start p w u c q r ops.length))
    (order p w u c q r) ops

def Matches (n : ℕ) {f : Fn I Unit} (b : Device f) (src : ℕ → I → ℕ)
    (xs : List (Layers.Layer (Token p))) (endRow : Layers.Layer (Token p)) :=
  ∀ s t base, Device.Realizes b (fields (p:=p) (w:=n)) reverseTag
    (src s) (Device.consecutive t) s t base xs endRow

theorem prepend (F : J → Expr I) (src : ℕ → I → ℕ) {f : Fn J Unit} {b : Device f}
    {xs : List (Layers.Layer (Token p))} {endRow : Layers.Layer (Token p)}
    (tail : Matches n b Device.consecutive xs endRow) :
    Matches n ((single F).prepend b) src
      (row (singleBatch p F src Device.consecutive)::xs) endRow := by
  intro s t base
  exact Device.Realizes.prepend fields_dagger rfl
    (single_realizes p n F src Device.consecutive s _ base) (tail _ t _)

theorem stages (n w u c q : ℕ) [NeZero u] (A : Pass) (i j : ℕ)
    (ops : List (Source.Opcode p)) :
    Matches n (Pulse.stages (predicate p w u q j) c (4*q) ops)
      Device.consecutive (Layers.replay (order p w u c q (.step A i j)) ops)
        (row (last p w u c q (.step A i j))) := by
  induction ops with
  | nil =>
    intro s t base
    exact single_realizes p n (Pulse.finalGate (predicate p w u q j) c (4*q))
      Device.consecutive Device.consecutive s t base
  | cons op xs ih =>
    exact prepend (Pulse.layer (k:=xs.length) (c:=c) (b:=4*q) (predicate p w u q j) op)
      Device.consecutive ih

theorem lower (n w u c q : ℕ) [NeZero u] (i : Option ℕ)
    (ops : List (Source.Opcode p)) :
    Matches n (lowerGates w u c ops) Device.consecutive
      (Layers.replay (order p w u c q (.test i)) ops) (row (last p w u c q (.test i))) := by
  induction ops with
  | nil =>
    intro s t base
    exact single_realizes p n (fun _ : Unit => terminal p w u c)
      Device.consecutive Device.consecutive s t base
  | cons op xs ih =>
    exact prepend (sendBit (w:=w) (u:=u) (c:=c) (k:=xs.length) op) Device.consecutive ih

theorem guard (n w q : ℕ) (z : Packet p u c) (A : Pass) (i j : ℕ)
    (ops : List (Source.Opcode p)) :
    Matches n (Stage.stage z (Stage.blank p) (checker ops A i (chooseAt p w u q j) c))
      (fun _ => LayerMount.src p w q) (stack w q z (.step A i j) ops)
        (row (last p w u c q (.step A i j))) :=
  prepend (Stage.prepareFormula (w:=w) (H:=2*q) z (Stage.blank p)) (fun _ => LayerMount.src p w q)
    (prepend (Pulse.start (b:=4*q) (n:=2*q) (u:=u) (c:=c) (k:=ops.length) (Stage.empty p w) A i)
      Device.consecutive (stages n w u c q A i j ops))

theorem detector (n w q : ℕ) (z : Packet p u c) (i : Option ℕ)
    (ops : List (Source.Opcode p)) :
    Matches n (Stage.stage z (Stage.blank p) (compileRead u c (2*q) (Stage.empty p w) i ops))
      (fun _ => LayerMount.src p w q) (stack w q z (.test i) ops)
        (row (last p w u c q (.test i))) :=
  prepend (Stage.prepareFormula (w:=w) (H:=2*q) z (Stage.blank p)) (fun _ => LayerMount.src p w q)
    (prepend (prepare (u:=u) (c:=c) (n:=2*q) (k:=ops.length) (Stage.empty p w) i)
      Device.consecutive (lower n w u c q i ops))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
