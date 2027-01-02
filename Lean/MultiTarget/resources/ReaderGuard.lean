import ReaderGuardLayout

/-! Read the actual opcode count and source instructions from the
serialized packet. A single row reader per opcode handles any number
of adaptive instructions, without a bound on family dimensions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open Source.Adaptive.Readout Hardware
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)

def ops (n : ℕ) (v : Packet p (U n) (C n)) (_ : List ℕ) :=
  a.code n v.1.keys

def length (d : ℕ) : Counter (packetInput p U C true) d
    (fun n v r => (ops a n v r).length) :=
  Layers.sourceLength (ops:=ops a)
    ((Counter.unary a.boundGen 1).congr
      (g:=fun n _ _ => a.uniform.time n) (by intros; rw [one_mul]))
    (fun n v _ => a.uniform.length n v.1.keys)
    (sourceAt a sz true (Counter.reg ⟨1,by omega⟩))

variable [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

abbrev BatchAt (p : Profile) (U C : ℕ → ℕ) (d : ℕ)
    (batch : ∀ n, Packet p (U n) (C n) → List ℕ → Streaming.Formula.Batch (Token p)) :=
  Streaming.Formula.Batch.Reader (formulaGates p) (packetInput p U C true) d (missing p) batch

abbrev Preparation (C : ℕ → ℕ) :=
  BatchAt p U C 5 (fun n v _ => front (W n) (a.uniform.time n) v)

structure Rows (C : ℕ → ℕ) (m : Dynamic.Task) where
  setup : BatchAt p U C 5 (fun n v r =>
    start p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r.tail.tail)
      (a.code n v.1.keys).length)
  advance : ∀ op, BatchAt p U C 5 (fun n v r =>
    step p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r.tail.tail)
      (Layers.pending (a.code n v.1.keys).length r) op)
  finish : BatchAt p U C 3 (fun n _ r =>
    last p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r))

variable [LinearOrder (Derive p)]

def layers {m : Dynamic.Task} (load : Preparation a C) (rs : Rows a C m) :
    Dynamic.DeviceLayers a sz m where
  stack n v r := stack (W n) (a.uniform.time n) v (Dynamic.request m r) (a.code n v.1.keys)
  last n _ r := row (last p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r))
  reader := Layers.programReader
    (pre:=fun n v _ => row (front (W n) (a.uniform.time n) v))
    (init:=fun n v r => row (start p (W n) (U n) (C n) (a.uniform.time n)
      (Dynamic.request m r) (a.code n v.1.keys).length))
    (step:=fun n _ r => order p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r))
    (ops:=ops a) (length a sz 3) (sourceAt a sz true Layers.opcodeIndex)
    (Layers.Row.batch reverseTag rfl load) (Layers.Row.batch reverseTag rfl rs.setup)
    (fun op => Layers.Row.batch reverseTag rfl (rs.advance op))
    (Layers.Row.batch reverseTag rfl rs.finish)
  realizes n v r _ := by
    have eq : Source.Adaptive.Readout.output a n v.1.keys = a.code n v.1.keys :=
      (a.generated n v.1.keys).2
    rw [← eq]
    unfold Dynamic.application
    cases Dynamic.request m r with
    | step A i j =>
      exact guard _ _ _ v A i j _ 0 (LayerMount.dst p _ _ _) ((LayerMount.spec p).room _ _)
    | test i =>
      exact detector _ _ _ v i _ 0 (LayerMount.dst p _ _ _) ((LayerMount.spec p).room _ _)

def indexed {m : Dynamic.Task} (load : Preparation a C) (rs : Rows a C m) :
    Indexed (packetInput p U C true) 3 (missing p) (Dynamic.deviceFields a sz m) :=
  Dynamic.DeviceLayers.indexed a sz (layers a sz load rs)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
