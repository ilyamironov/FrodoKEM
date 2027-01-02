import AddressStates
import AddressTime
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Schedule
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open Frodo Figure5Profile Figure5QuantumCPA
open scoped Classical
set_option synthInstance.maxSize 8500
set_option maxRecDepth 8800
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
noncomputable section
variable {p : Profile} {u c v : ℕ → ℕ} (s : Schedule p u c v)
theorem budget_floor (j t l : ℕ) :
    s.uniform.time j ≤ s.time j t l ∧ s.uniform.time j ≤ s.space j t l := by
  constructor
  · unfold time startup frontend
    omega
  · unfold space memory bank Uniform.space Machine.space
    omega

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Schedule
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
set_option maxHeartbeats 145000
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

variable (impl : ∀ i pkt, Implements a sz i pkt g)
    (printer : Uniform (MatrixOracle.Packed.PacketBits p users caps)
      (tokens a sz (placeWidth a sz) (placed a sz g)))

include z in
theorem schedule_floor (t l : ℕ) :
    let s := placedSchedule a sz g impl printer
    2*((2*U+2)*2^exponent p)+1 ≤ s.time j t l ∧
    2*((2*U+2)*2^exponent p)+1 ≤ s.space j t l ∧
    2^exponent p ≤ 18*s.uniform.machine.states := by
  intro s
  have price : 2*((2*U+2)*2^exponent p)+1 ≤ s.uniform.time j :=
    terminal_time a sz j z g (impl j z) printer.withClock.1
  exact ⟨price.trans (s.budget_floor j t l).1,price.trans (s.budget_floor j t l).2,
    terminal_state_floor a sz j z g (impl j z) printer.withClock.1⟩

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
