import LanePins
import LanePanelLast

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

variable (L : Layout p m n)
def Layout.front : List (Op p n) := UniformGate.Placement.lift L.face (Panel.prepare p)
def Layout.middle : List (Op p n) := UniformGate.Placement.lift L.bank (Bank.code p m A s₀)
def Layout.back : List (Op p n) := UniformGate.Placement.lift L.face (daggerBlock (Panel.prepare p))
def Layout.finalStep : List (Op p n) := UniformGate.Placement.lift L.face (Panel.finish p)
def Layout.program : List (Op p n) := L.front ++ L.middle ++ L.back ++ L.finalStep
def Layout.code : List (AddressWire.Instr p n) := L.program.map AddressWire.Instr.legacy

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
