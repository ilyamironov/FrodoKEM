import AddressWire
import MonitorBoardWidth
import AddressDetector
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
set_option maxHeartbeats 530000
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
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Detector
open WideRead.Board (wired wired_length wired_calls wired_bill operations)
open AddressWire (Instr)
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j
variable (idx : Option ℕ)

/-- A probe and the terminal decision use exactly the same wire injection.
The list depends only on the packet, source family, size and probe number. -/
def code : List (Instr p (d+1)) :=
  AddressWire.Install.code (wires a sz j) (wired W Q S z idx ops valid)

def size (p : Profile) (w u c q : ℕ) :=
  operations p w u c q + 6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p

theorem length : (code a sz j z idx).length ≤ size p W U cap Q := by
  rw [code,AddressWire.Install.length]
  exact wired_length W Q S z idx ops valid

theorem encoded :
    (AddressWire.Binary.encode (code a sz j z idx)).length ≤
      size p W U cap Q * AddressWire.Binary.lineCap p d :=
  (AddressWire.Binary.encode_le _).trans (Nat.mul_le_mul_right _ (length a sz j z idx))

theorem calls : (AddressWire.run (code a sz j z idx)).calls = 2*U+1 := by
  rw [code,AddressWire.Install.calls]
  exact wired_calls W Q S z idx ops valid

theorem bill (t : ℕ) :
    AddressWire.bill t (code a sz j z idx) ≤
      WideRead.Board.time p W U cap Q t + 6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p := by
  rw [code,AddressWire.Install.cost]
  exact wired_bill W Q S z idx ops valid t

theorem charged (t : ℕ) :
    PrivateCoins.seedBits t (Figure5LimitedEncoding.bits p) +
      AddressWire.bill t (code a sz j z idx) ≤ AddressWire.time p t (size p W U cap Q) ∧
    Storage.bits (AddressWire.Space p (d+1)) + (portWidth p+1) + Horner.scratch p (2*t) +
      PrivateCoins.seedBits t (Figure5LimitedEncoding.bits p) ≤ AddressWire.space p (d+1) t := by
  obtain ⟨ht,hs⟩ := AddressWire.charged (code a sz j z idx) t
  exact ⟨ht.trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (length a sz j z idx)) _) _),hs⟩

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
