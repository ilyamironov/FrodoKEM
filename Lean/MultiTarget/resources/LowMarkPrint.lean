import LowCorePrint
import LowLoadPrint
import LowMarker
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (missing plan formulaGates index0 safe)
open Formula (Scanned)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "G" => formulaGates p
local notation "zero₀" => missing p
local notation "D" => placeWidth a sz
attribute [local irreducible] placeWidth

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

def markerPrint : Script In d (fun j z r => AddressWire.Binary.encode (code a sz j z (i j z r))) :=
  let l := loadPrint a sz (i:=i) slot
  ((l.append (corePrint a sz (i:=i) slot)).append l).congr (by
    intros
    rw [code,AddressWire.Binary.encode_append,AddressWire.Binary.encode_append])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
