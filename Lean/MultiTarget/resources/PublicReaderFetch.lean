import PublicPrepare
import PublicPrepareCost
import PublicDecision

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Prepare
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C

variable (i : ℕ) (z : Packet p (U i) (C i)) (j : Fin (SynthReader.Detector.count (a.uniform.time i)))

/-- One probe or terminal row. All three machines read the same serialized packet. -/
def fetch := do
  let b ← readRow a sz (script a sz) i (MatrixOracle.serial true z) j
  let d ← @Address.decoded X hu i z
  let e ← @Decision.decoded X hu hc i z
  return (b.1,d.1,e.1)

theorem fetch_eq : fetch a sz i z j =
    SynthReader.Detector.fetch (W i) (Q i) (K X i) z (Readout.output a i z.1.keys)
      (Readout.output_le a i z.1.keys) j := by
  rw [fetch,readRow_eq a sz (script a sz) i z j]
  exact @Decision.fetch_exact X hu hc i z (Readout.output a i z.1.keys)
    (Readout.output_le a i z.1.keys) j

end Prepare
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
