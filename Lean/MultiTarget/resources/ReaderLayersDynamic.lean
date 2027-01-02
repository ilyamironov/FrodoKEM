import ReaderLayersMount
import ReaderEngine

/-! The same mounting theorem applies to every guard, every indexed
probe and the final test. The work width and source clock are obtained
from the source printers. The output address is the physical signal. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Hardware
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

def application (m : Task) (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ) :
    LayerMount.Body p (W n) (a.uniform.time n) ((full p).room a sz n) :=
  match request m r with
  | .step A t j =>
    let ops := Source.Adaptive.Readout.output a n v.1.keys
    let key := chooseAt p (W n) (U n) (a.uniform.time n) j
    LayerMount.stage v (checker ops A t key (C n))
      (roomOk v ops (output_le a n v.1.keys) A t key ((full p).enough a sz n))
  | .test i => LayerMount.stage v (Stage.reader a n (C n) v i)
      (Stage.enough a n (C n) v i ((full p).room a sz n) ((full p).fits a sz n))

theorem application_eq (m : Task) (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ) :
    (application a sz m n v r).word = deviceFields a sz m n v r := by
  unfold application deviceFields device
  cases request m r <;> rfl

structure DeviceLayers (m : Task) where
  stack : Layers.Stack (Token p) (fun n => Packet p (U n) (C n))
  last : Layers.Final (Token p) (fun n => Packet p (U n) (C n))
  reader : Layers.Reader (packetInput p U C true) 3 (missing p) stack last
  realizes : ∀ n x r, r.length = 3 →
    (application a sz m n x r).realizes (stack n x r) (last n x r)

def DeviceLayers.indexed {m : Task} (layers : DeviceLayers a sz m) :
    Indexed (packetInput p U C true) 3 (missing p) (deviceFields a sz m) :=
  let work : Counter (packetInput p U C true) 3 (fun n _ _ => W n) :=
    (Counter.unary a.widthGen 1).congr (by intros;rw [one_mul])
  let clock : Counter (packetInput p U C true) 3 (fun n _ _ => a.uniform.time n) :=
    (Counter.unary a.boundGen 1).congr (by intros;rw [one_mul])
  (LayerMount.indexed (application a sz m) layers.reader layers.realizes work clock
    (signal a sz)).congr (fun n x r _ => application_eq a sz m n x r)

def fromLayers (layers : ∀ m, DeviceLayers a sz m)
    (leaves : Indexed (packetInput p U C true) 1 (missing p)
      (fun n x r => (leaf a sz n x r).map fields)) : Kernels a sz :=
  ⟨fun m => DeviceLayers.indexed a sz (layers m),leaves⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
