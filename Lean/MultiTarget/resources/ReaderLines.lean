import ReaderObsCore
import StreamPacket
import PulseEmit

/-! The four numeric and finite fields observed by the physical serializer. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open MatrixOracle (Packet serial)
open Streaming (atReg cap Counter Read packetInput)
variable {p : Profile} {U C W : ℕ → ℕ} {d w : ℕ}

abbrev RawGate (p : Profile) := ℕ × ℕ × ℕ × Token p

def fields (g : Local (Header p) (w+1)) : RawGate p :=
  (PulseEmit.wireA g,PulseEmit.wireB g,PulseEmit.wireC g,PulseEmit.code g)


end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
