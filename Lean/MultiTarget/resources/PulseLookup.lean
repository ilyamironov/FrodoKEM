import PulseCases
import PulseEmit
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Assembler (ins)
open Routed (ScriptAt)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-! A sufficient uniformity condition in terms of individual fields.
The machines read the actual packet. There is no extra tape or advice
argument. A branch consists of a guard, controlled gates and the inverse
guard, indexed by the mixed-radix alternative number. -/

abbrev FieldAccess (d : ℕ) :=
  PulseEmit.Lines p U C ((full p).wires a sz) d

structure Indexing where
  boot : FieldAccess a sz 4 (partAt a sz (fun _ => .boot))
  pre : FieldAccess a sz 6 (partAt a sz (fun r => .pre (atReg 3 r)))
  post : FieldAccess a sz 6 (partAt a sz (fun r => .post (atReg 3 r)))
  probe : FieldAccess a sz 2 (readAt a sz (fun r => some (atReg 1 r)))
  finalTest : FieldAccess a sz 0 (readAt a sz (fun _ => none))

def indexedRead {d : ℕ} (probe : List ℕ → Option ℕ)
    (r : FieldAccess a sz d (readAt a sz probe)) :
    ScriptAt p U C d (fun i v ctx => ins (((full p).blocks a sz i v).read (probe ctx))) :=
  r.print.congr (fun i v ctx _ => congrArg _ (readAt_eq a sz probe i v ctx))

def assemble (g : Indexing a sz) : Bodies a sz where
  boot := emitStep a sz (fun _ => .boot) g.boot.print
  pre := emitStep a sz (fun r => .pre (atReg 3 r)) g.pre.print
  post := emitStep a sz (fun r => .post (atReg 3 r)) g.post.print
  probe := indexedRead a sz _ g.probe
  finalTest := indexedRead a sz _ g.finalTest

variable (g : Indexing a sz)

def physicalSchedule := schedule a sz (assemble a sz g)

theorem generates (i : ℕ) (A : MatrixOracle.Oracle p) (v : PublicData p (U i) (C i)) :
    let f := physicalSchedule a sz g
    let pkt := (v,MatrixOracle.registered A v.keys)
    f.uniform.machine.emits i (serial true pkt) (f.uniform.time i) ((full p).tape a sz i pkt) ∧
      f.build i A v = (full p).parseAt a sz i A v := by
  intro f pkt
  have eq := printer_ok a sz (assemble a sz g) i A v
  refine ⟨?_,eq.2⟩
  exact f.uniform.generates i pkt

theorem indexed_preservation {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Corresponds a (physicalSchedule a sz g) base i) ∧
    (Poly (MatrixOracle.time sz a (physicalSchedule a sz g) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (physicalSchedule a sz g) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (physicalSchedule a sz g) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (physicalSchedule a sz g) (amplify a))) :=
  uniform_preservation a sz (assemble a sz g) base

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
