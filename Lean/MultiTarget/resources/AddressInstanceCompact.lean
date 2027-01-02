import AddressInstancePins
import PublicRegister
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact
open Compact.Placement
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2

/-- Public scan lookup in the full register, with the selector, auxiliary
bank and private port reserved as spectator registers. -/
def scanLeaf : Program p Z :=
  (publicPart (Aux p U) (SynthScan.ask p M (addressWidth p) Y)).reserve (Register p N)

def scanPlan : Plan (layoutBoard a sz j)
    (Shared.Circuit.layout (Register p N) (Shared.Circuit.layout (Aux p U)
      (Shared.Circuit.layout (Port p) (SynthScan.wire p M (addressWidth p) Y)))) (publicAddr p) := by
  unfold layoutBoard
  apply AddressWire.Plan.resize
  unfold packBoard
  apply Plan.prepend
  apply Plan.prepend
  apply Plan.prepend
  exact Plan.scanPort (I:=Y) (a:=addressWidth p) p M _

/-- The unpermuted private port. A data-dependent address permutation
would require a separate circuit for computing it. -/
def directLeaf : Program p Z :=
  ((Program.lookup (AddressWire.Plan.direct p P) (privateCode p)).reserve (Aux p U)).reserve
    (Register p N)

def directPlan : Plan (layoutBoard a sz j)
    (Shared.Circuit.layout (Register p N) (Shared.Circuit.layout (Aux p U)
      (AddressWire.Plan.direct p P))) (privateAddr p) := by
  unfold layoutBoard
  apply AddressWire.Plan.resize
  unfold packBoard
  apply Plan.prepend
  apply Plan.prepend
  exact Plan.hashPort (I:=P) p _

def addressRegister (x : Z) : AddressWire.Space p (placeWidth a sz j+1) :=
  (AddressWire.empty p,register a sz j z x)

def scanFragment : Fragment (addressRegister a sz j z) (scanLeaf a j (caps:=caps)) :=
  AddressWire.Plan.shared (run a sz j z).initial (scanPlan a sz j)

def directFragment : Fragment (addressRegister a sz j z) (directLeaf a j (caps:=caps)) :=
  AddressWire.Plan.privateHash (run a sz j z).initial (directPlan a sz j)

theorem scanFragment_cost (t : ℕ) :
    AddressWire.charge t (scanFragment a sz j z).code ≤
      6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 + 2*(placeWidth a sz j+1) ∧
    (scanFragment a sz j z).code.length ≤
      6*rowBits p + 2*keyBits p + 1 + 2*(placeWidth a sz j+1) :=
  AddressWire.Plan.shared_cost (run a sz j z).initial (scanPlan a sz j) t

theorem directFragment_cost (t : ℕ) :
    AddressWire.charge t (directFragment a sz j z).code ≤
      6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p +
        PrivateCoins.queryWork t (Figure5LimitedEncoding.bits p) + 2*(placeWidth a sz j+1) ∧
    (directFragment a sz j z).code.length ≤
      6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p + 1 + 2*(placeWidth a sz j+1) :=
  AddressWire.Plan.private_cost (run a sz j z).initial (directPlan a sz j) t

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
