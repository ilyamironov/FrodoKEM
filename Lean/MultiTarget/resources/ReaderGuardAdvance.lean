import ReaderGuardTransition
import ReaderNext

/-! Indexed ordinary and pulse rows for an arbitrary source instruction.
The suffix width comes from the actual opcode list. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} {d : ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    {m b : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (bound : Counter (packetInput p U C true) d m)
    (branch : Counter (packetInput p U C true) d b)
    [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

def directStep (op : Source.Opcode p) : BatchAt p U C d (fun n v r =>
    normal p (sendBit (w:=W n) (u:=U n) (c:=C n) (k:=m n v r) op)) :=
  Streaming.Formula.Batch.ranged (cellCount a sz bound)
    (by
      intro n x r t i
      exact congrArg (t+·)
        (Rank.position_enum (A:=Cell p (W n) (U n) (C n) (m n x r)) i))
    (fun src => scanSend a sz src (bound.weakenBy 2) (Counter.reg ⟨1,by omega⟩) op)
    (by
      intro s src n x r _ i hi
      let J := Cell p (W n) (U n) (C n) (m n x (r.drop 2))
      exact scanSend_eq a sz src (bound.weakenBy 2) (Counter.reg ⟨1,by omega⟩) op n x r
        (Rank.enum J i) (hi.trans (Rank.position_enum (A:=J) i).symm))

def pulseStep (op : Source.Opcode p) : BatchAt p U C d (fun n v r =>
    normal p (Pulse.layer (k:=m n v r) (b:=4*a.uniform.time n) (c:=C n)
      (predicate p (W n) (U n) (a.uniform.time n) (b n v r)) op)) :=
  Streaming.Formula.Batch.ranged (pinCount a sz bound)
    (by
      intro n x r t i
      let J := Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (m n x r)
      exact congrArg (t+·) (Rank.position_enum (A:=J) i))
    (fun src => scanPulse a sz src (bound.weakenBy 2) (Counter.reg ⟨1,by omega⟩)
      (branch.weakenBy 2) op (nextAt a sz op))
    (by
      intro s src n x r _ i hi
      let J := Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (m n x (r.drop 2))
      exact scanPulse_eq a sz src (bound.weakenBy 2) (Counter.reg ⟨1,by omega⟩)
        (branch.weakenBy 2) op (nextAt a sz op) n x r (Rank.enum J i)
        (hi.trans (Rank.position_enum (A:=J) i).symm))

def advance (task : Dynamic.Task) (op : Source.Opcode p) : BatchAt p U C 5 (fun n v r =>
    step p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request task r.tail.tail)
      (Layers.pending (a.code n v.1.keys).length r) op) := by
  let suffix := Layers.remaining (length a sz 3)
  let addr := Counter.reg (input:=packetInput p U C true) (d:=3) ⟨0,by decide⟩
  cases task with
  | boot | pre | post => exact pulseStep a sz suffix addr.weaken.weaken op
  | probe | finalTest => exact directStep a sz suffix op

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
