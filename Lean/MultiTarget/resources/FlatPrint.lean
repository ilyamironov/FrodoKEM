import FlatControl
import FlatIndex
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

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

open private Flat.number from FlatControl
open AddressWire.Binary (encode_append)

variable {d : ℕ}
local notation "fmt" => fun j => BitRecord.selectionFormat (Classical.arbitrary (Field p)) (widths j)
local notation "H" => fun j => 2*a.uniform.time j
local notation "B" => fun j => Physical.entryWidth p (widths j)

def writeScript : Script In d (fun j _ _ => AddressWire.Binary.encode (write a sz j)) :=
  let bits := Flat.number a sz (d:=d+2) PublicGen.Expr.entry
  let count := Flat.number a sz (d:=d+2) (2*PublicGen.Expr.q)
  let row := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let bit := Counter.reg (input:=In) (d:=d+2+2) ⟨1,by omega⟩
  let work := Flat.number a sz (d:=d+2+2) PublicGen.Expr.w
  let val := formatReader p (Classical.arbitrary (Field p)) (w:=widths) work bit
  controlLoop a sz (recordReader p (b:=B) (h:=H) (f:=fmt) bits count row val)

/-- Emit the complete sequence on one tape without intermediate parsers. -/
def script : Script In d (fun j z _ => AddressWire.Binary.encode (code a sz j z)) :=
  (((Spread.prepareScript a sz).append (writeScript a sz)).append
    (Spread.unprepareScript a sz)).congr (by
      intro j z r _
      simp only [code,encode_append])

def printer := (script a sz (d:=0)).uniform


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
