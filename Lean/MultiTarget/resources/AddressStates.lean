import AddressStatesControl
import AddressTerminal
import AddressLeafwise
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
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact
open AddressLimit
open MatrixOracle.BitContract (privateCount)

variable (g : Expander a sz)
local notation "physicalList" => listing a sz (placeWidth a sz) (placed a sz g) j z
local notation "word" => tokens a sz (placeWidth a sz) (placed a sz g)

/-- A single packet with a correct terminal block forces this many
transition states, even if all letters are reprinted many times. -/
theorem terminal_states (h : Implements a sz j z g)
    (printer : Uniform (MatrixOracle.Packed.PacketBits p users caps) word) :
    privateCount p ≤ 18*printer.machine.states + 1 :=
  AddressLimit.terminal_states (placed a sz g j z) (run a sz j z) (fun _ => rfl)
    h.decide (by rw [terminal_calls]; omega) printer.machine (printer.generates j z)

theorem terminal_state_floor (h : Implements a sz j z g)
    (printer : Uniform (MatrixOracle.Packed.PacketBits p users caps) word) :
    2^exponent p ≤ 18*printer.machine.states := by
  have upper := terminal_states a sz j z g h printer
  exact (private_floor p).trans (Nat.sub_le_iff_le_add.mpr upper)

theorem terminal_states_640 (gen : KEM.Generator)
    (a : Source.Family (⟨.l640,.standard,gen⟩ : Profile) users widths)
    (z : Packet (⟨.l640,.standard,gen⟩ : Profile) U cap)
    (g : Expander a sz) (h : Implements a sz j z g)
    (printer : Uniform (MatrixOracle.Packed.PacketBits _ users caps)
      (tokens a sz (placeWidth a sz) (placed a sz g))) :
    2^78139 ≤ printer.machine.states := by
  have e : exponent (⟨.l640,.standard,gen⟩ : Profile) = 5+78139 := by cases gen <;> decide
  have hs := terminal_state_floor a sz j z g h printer
  rw [e,pow_add] at hs
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (show 18 ≤ 2^5 by decide)).trans hs)
    (by decide)

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
