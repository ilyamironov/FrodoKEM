import SlotScript
import JointBody

/-! The complete elementary body follows from the slot agreements on
reachable states. This theorem requires no implementation on unused words. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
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
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open AddressWire.Factory (Block)
open AddressWire.Binary (encode_append)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool Join.tags Flat.code
variable (b : Blocks a sz) (j : ℕ) (z : Packet p (users j) (caps j))
attribute [local irreducible] printer script tailScript pieces

local notation "m₀" => printer a sz b
local notation "d₀" => width a sz j
local notation "xs" => code a sz b j z
local notation "reg" => AddressWire.Space p (d₀+1)
open Control.Structural Physical
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (h : Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "load" => fun A i x => Route.pad a sz j (loaded a sz j z h T A i x)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))
local notation "flat" => Flat.code a sz j z

/-- Each equality concerns a single slot. The initial state is the output
of the elementary selection circuit on a live loaded basis word. Later
slots can receive entangled states. -/
def Refines (mode : AddressWire.Mode p d₀) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    Agrees h T mode (pieces a sz b j z) 0 (slots a sz j z) tags
      (Assembly.gate h T (mode flat) (Loader.vector (load A i x)))

theorem body (mode : AddressWire.Mode p d₀) (ev : Executes h T mode)
    (localOk : Refines a sz b j z h T mode)
    (spec : Body a sz j z h T (Assembly.gate h T (middle a sz j z mode))) :
    Body a sz j z h T (Assembly.gate h T (mode xs)) := by
  intro A ha i hi x hx
  have e := substitute h T mode ev flat (pieces a sz b j z) (slots a sz j z) tags
    (Loader.vector (load A i x)) (localOk A ha i hi x hx)
  exact e.trans (spec A ha i hi x hx)

variable {t : ℕ} (c : Coins p t)
local notation "ht" => PrivateCoins.eval c

theorem verified (ideal : Refines a sz b j z h T AddressWire.run)
    (seeded : Refines a sz b j z ht T (AddressWire.seeded c)) :
    let sim := (m₀).machine.run j (In j z) ((m₀).time j)
    sim.state = none ∧ sim.output = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p d₀ sim.output = some xs ∧
    Body a sz j z h T (Assembly.gate h T (AddressWire.run xs)) ∧
    Body a sz j z ht T (Assembly.gate ht T (AddressWire.seeded c xs)) := by
  obtain ⟨stop,out,parsed⟩ := printed a sz b j z
  exact ⟨stop,out,parsed,
    body a sz b j z h T _ (Machine.logical h T _) ideal (all_ideal a sz j z h T),
    body a sz b j z ht T _ (Machine.physical c T _) seeded (all_seeded a sz j z T c)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
