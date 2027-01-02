import CoherentSpace
import CoherentPins
import SynthScan
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
abbrev Stack (p : Profile) (w u q k l : ℕ) :=
  Word (Pins.Code p w u q) × QROM.Word (rowBits p) × Coherent.Space p w q k l

abbrev Hardware (p : Profile) (w u q k l : ℕ) :=
  SynthScan.Work p (2*(q+q)+2) (addressWidth p) (Stack p w u q k l)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
