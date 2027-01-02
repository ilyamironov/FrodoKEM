import LowSelection
import LowPassPrint
import LowScanPrint
import LowSpread
import LowWritePrint
import MonitorFive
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

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

open UniformCircuit.Routine.Streaming
open AddressWire.Binary (encode_append)
variable {d : ℕ}
local notation "In" => packetInput p users caps true

def prepareScript : Script In d (fun j z _ => AddressWire.Binary.encode (prepare a sz j z)) :=
  (((CopyKey.passScript a sz).append (Scan.scanScript a sz)).append (First.script a sz)).congr (by
    intro j z r _
    simp only [prepare,encode_append])

def unprepareScript : Script In d (fun j z _ => AddressWire.Binary.encode (unprepare a sz j z)) :=
  (((First.script a sz).append (Scan.scanScript a sz)).append (CopyKey.passScript a sz)).congr (by
    intro j z r _
    simp only [unprepare,encode_append])

def script : Script In d (fun j z _ => AddressWire.Binary.encode (selection a sz j z)) :=
  (((prepareScript a sz).append (writeScript a sz)).append (unprepareScript a sz)).congr (by
    intro j z r _
    simp only [selection,encode_append])

/-- The machine uses only the work register of the original interpreter. -/
def selectorEngine : Engine a sz where
  code i z := selection a sz i z
  print := script a sz

def printer := (script a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
