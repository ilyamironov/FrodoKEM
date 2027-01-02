import JoinFrameDecode
import JointRun
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Frame
open UniformCircuit.Routine.Streaming
open AddressWire.Binary.Framing (Symbol)
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "D" => placeWidth a sz j
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
local notation "Q" => a.uniform.time j
local notation "U" => users j

local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "W" => widths j
attribute [local irreducible] printer
def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U (caps j)) :=
  program a sz j (data,MatrixOracle.registered A data.keys) AddressWire.run

theorem build_eq :
    build a sz j = Reserve.build a sz j (fun pkt => middle a sz j pkt AddressWire.run) := by
  funext A data
  exact program_eq a sz j (data,MatrixOracle.registered A data.keys) AddressWire.run

theorem corresponds {Y : Type} (base : Y → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz j) := by
  rw [build_eq]
  exact Reserve.corresponds a sz j (fun pkt => middle a sz j pkt AddressWire.run) base
    (fun pkt h T => all_ideal a sz j pkt h T)

variable (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
open Physical QuantumDecapInstrument.Sequence
local notation "R" => Routed.Joint.programs a j (caps j) z ht T
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))

theorem seeded_basis (base : Ietf.Primitives) :
    BasisParts (Reserve.layout a sz j z ht T) ht T z.1.candidate
      (Control.compile (R).tree (Coherent.source_fits a j (caps j) z ht T base)
        v₀ (Coherent.Synth.norm_input p W) (Physical.emptyEntry p W)).plan
      (program a sz j z (AddressWire.seeded coin)) := by
  rw [program_eq]
  exact Reserve.seeded_basis a sz j z T (middle a sz j z (AddressWire.seeded coin)) coin base (all_seeded a sz j z T coin)


local notation "V" => (1+8*Q)*(4*Q)
local notation "M" => 2*(Q+Q)+2
theorem pass_queries (h : Tape p) (n : ℕ) :
    let s := program a sz j z AddressWire.run
    (s.compile n).program.calls = V*(4*U+20) + (8*Q+2)*(2*U+1) ∧
    ((s.compile n).program.lower h).queries = V*(4*M+4) := by
  have e := Join.pass_queries a sz j z h n
  dsimp only at e ⊢
  rw [Join.parsed] at e
  rw [program_eq]
  exact e

end Frame


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
