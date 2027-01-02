import JoinFrameDecode
import SlotVerified
import SlotBudget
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
set_option maxHeartbeats 85000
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

namespace Elementary
structure Listing where
  gates : ∀ i, Packet p (users i) (caps i) → AddressWire.Factory.Block p (Route.width a sz i)
  emit : Script In 0 (fun i z _ => AddressWire.Binary.encode (gates i z))

variable (b : Listing a sz)
local notation "ops₀" => b.gates j z
attribute [local irreducible] script Slot.script Slot.code

def lastBits := AddressWire.Binary.encode ops₀
def stream := (word a sz j z).flatMap AddressWire.Binary.Framing.bits ++ lastBits a sz j z b

/-- With slot scripts the whole listing, including the controller, has
one binary printer and no unitary argument to its decoder. -/
def printer : Uniform In (fun i x => stream a sz i x b) :=
  combine (input:=In) (xs:=fun i x => word a sz i x) (ys:=fun i x => lastBits a sz i x b)
    (script a sz) b.emit

local notation "m₀" => printer a sz b
attribute [local irreducible] printer

def parse (raw : List Bool) : Option (Panel p D × AddressWire.Factory.Block p d₀) := do
  let (x,rest) ← read p D raw
  let body ← AddressWire.Binary.parse p d₀ rest
  return (x,body)


theorem parse_ok (xs : AddressWire.Factory.Block p d₀) :
    parse a sz j ((word a sz j z).flatMap AddressWire.Binary.Framing.bits ++
      AddressWire.Binary.encode xs) = some (panel a sz j z,xs) := by
  rw [parse,read_ok]
  simp only [Option.bind_eq_bind,Option.bind_some,AddressWire.Binary.parse_encode]
  rfl

theorem emitted :
    let cfg := (m₀).machine.run j (In j z) ((m₀).time j)
    cfg.state = none ∧ parse a sz j cfg.output = some (panel a sz j z,ops₀) := by
  have info := measured m₀ j z
  exact ⟨info.1,(congrArg (parse a sz j) info.2.1).trans (parse_ok a sz j z ops₀)⟩


def install (impl : Slot.Blocks a sz) : Listing a sz :=
  ⟨Slot.code a sz impl,Slot.script a sz impl⟩

variable (impl : Slot.Blocks a sz)
variable (h : Tape p) (T : Table p) {t : ℕ} (c : Coins p t)
local notation "ht" => PrivateCoins.eval c
local notation "actual" => Slot.code a sz impl j z
local notation "pr" => printer a sz (install a sz impl)

theorem verified (hi : Slot.Refines a sz impl j z h T AddressWire.run)
    (hs : Slot.Refines a sz impl j z ht T (AddressWire.seeded c)) :
    let cfg := (pr).machine.run j (In j z) ((pr).time j)
    cfg.state = none ∧ parse a sz j cfg.output = some (panel a sz j z,actual) ∧
    Body a sz j z h T (Assembly.gate h T (AddressWire.run actual)) ∧
    Body a sz j z ht T (Assembly.gate ht T (AddressWire.seeded c actual)) := by
  have e := emitted a sz j z (install a sz impl)
  exact ⟨e.1,e.2,
    Slot.body a sz impl j z h T _ (Machine.logical h T _) hi (all_ideal a sz j z h T),
    Slot.body a sz impl j z ht T _ (Machine.physical c T _) hs (all_seeded a sz j z T c)⟩

end Elementary
end Frame
end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
