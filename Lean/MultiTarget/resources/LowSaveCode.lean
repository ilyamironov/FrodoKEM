import LowSavePlace
import LowInvoice
import FlatHistory
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open SelectWrite
open Structural.Control AddressWire.Install
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open FreeDetect (Port clear)
open Physical.Suffix
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j))
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "X" => PublicGen.ofFamily a sz
local notation "D" => placeWidth a sz j
local notation "A" => addressWidth p
local notation "B" => entryWidth p W
local notation "H" => 2*Q
local notation "S" => BitSparse.Packed.reserveSize p W Q (SynthField.need p W)
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q H
local notation "cx" => BitRecord.Select.direct p
local notation "right" => PublicGen.Expr.eval X (Routing.right p) j
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "hist" => PublicGen.Expr.eval X (Routing.history p) j
local notation "pt" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "J" => Coherent.Space p W Q (SynthField.need p W) ℓ
local notation "m₀" => Classical.arbitrary (Field p)
local notation "blank" => Physical.emptyEntry p W

open private Machine.Mark.Low.ordered from LowInvoice
/-- The two controls are the payload's save-reply tag and its one-hot row.
    The input wires read the live reply and both temporary bits are restored. -/
def code := Route.Flat.program (Save.place a sz j).board p (BitRecord.replyFormat p W)

theorem elementary : ∀ g ∈ code a sz j, MarkGate.Elementary g :=
  Machine.Mark.Low.ordered _ _ _

theorem price (fee : ℕ) :
    (code a sz j).length ≤ 2*Q*(9*BitRecord.gateBound (Physical.entryWidth p W)) ∧
    AddressWire.charge fee (code a sz j) = (code a sz j).length ∧
    ∀ v x, (AddressWire.run (code a sz j)).weighted v x 0 = 0 :=
  ⟨Route.Flat.program_length _ _ _,Route.elementary_charge _ (elementary a sz j) fee,
    fun v x => Route.elementary_weighted _ (elementary a sz j) v x⟩

theorem seeded {t : ℕ} (c : Coins p t) (T : Table p) :
    (AddressWire.compile c (code a sz j)).run T =
      gate (PrivateCoins.eval c) T (AddressWire.run (code a sz j)) :=
  Route.Flat.program_seeded ..

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
