import ReaderGuardAdvance
import ReaderSetup
import ReaderGuardDetector
import ReaderLeaf

/-! The five readers of the uniform adaptive monitor. A single schedule
works for the entire input family, including size-varying work, history,
user and challenge banks. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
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
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
variable {u c : ℕ} [NeZero u]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]


def rows (m : Dynamic.Task) : Guard.Rows a C m where
  setup := Guard.setup a sz m
  advance := Guard.advance a sz m
  finish := Guard.finish a sz m

def kernels : Dynamic.Kernels a sz where
  deviceReader m := Guard.indexed a sz (Guard.preparation a sz) (rows a sz m)
  leafReader := Dynamic.leafReader a sz

def readers : Indexing a sz := Dynamic.build a sz (kernels a sz)

def monitor := physicalSchedule a sz (readers a sz)

theorem emitted (i : ℕ) (A : MatrixOracle.Oracle p) (v : PublicData p (U i) (C i)) :
    let f := monitor a sz
    let pkt := (v,MatrixOracle.registered A v.keys)
    f.uniform.machine.emits i (serial true pkt) (f.uniform.time i) ((full p).tape a sz i pkt) ∧
      f.build i A v = (full p).parseAt a sz i A v :=
  generates a sz (readers a sz) i A v

theorem preservation {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Corresponds a (monitor a sz) base i) ∧
    (Poly (MatrixOracle.time sz a (monitor a sz) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (monitor a sz) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (monitor a sz) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (monitor a sz) (amplify a))) :=
  indexed_preservation a sz (readers a sz) base

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
