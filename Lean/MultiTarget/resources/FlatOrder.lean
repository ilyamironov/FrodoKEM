import SelectWriteActive
import ReaderExpr
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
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
open Routed.Joint.Switch.Focus (missing plan formulaGates fields indexedEmit)

open BitRecord (Format)
variable {m b d n : ℕ}

/-- Enumerate the payload explicitly. The reference layer allows any
    enumeration, including a classically chosen order. -/
def record (H : Type) (f : Format m b) (i : Fin d) :=
  (BitRecord.mark f i).emit H ++
    (List.finRange b).flatMap ((BitRecord.applyMask f i).issue H) ++
    (BitRecord.mark f i).emit H

def cell (p : Profile) (f : Format m b) (i : Fin d) :=
  Structural.Control.compileAll (Structural.Control.compileAll (record (Header p) f i))

def one (B : SelectWrite.Board n m b d) (p : Profile) (f : Format m b) (i : Fin d) :=
  (UniformGate.Placement.lift (B.wires i)
    ((cell p f i).map Op.localGate)).map AddressWire.Instr.legacy

def program (B : SelectWrite.Board n m b d) (p : Profile) (f : Format m b) :=
  (List.finRange d).flatMap (one B p f)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
