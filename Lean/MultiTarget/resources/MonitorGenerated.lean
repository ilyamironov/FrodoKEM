import MonitorFive
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open AddressWire.Factory (Block Core Stream Image)
open AddressWire.Binary (encode encode_append)
open AddressWire (Instr)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Stack (bindReg under)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
local notation "size" => placeWidth a sz
local notation "Q" => a.uniform.time
local notation "N" => fun i => wires p (W i) (U i) (C i) (Q i) (2*Q i)

variable (b : Engine a sz)

private theorem roundtrip {l : ∀ i, Packet p (U i) (C i) → AddressWire.Binary.Listing p (W i)}
    (m : AddressWire.Binary.Printers In l) (i : ℕ) (z : Packet p (U i) (C i)) :
    let f := m.uniform
    let raw := MatrixOracle.serial true z
    f.machine.emits i raw (f.time i) (AddressWire.Binary.emit (l i z)) ∧
    AddressWire.Binary.read p (W i) (f.machine.run i raw (f.time i)).output =
      some (l i z) :=
  ⟨m.uniform.generates i z,m.from_input i z⟩

theorem generated (i : ℕ) (z : Packet p (U i) (C i)) :
    let f := (printers a sz b).uniform
    let raw := MatrixOracle.serial true z
    f.machine.emits i raw (f.time i) (AddressWire.Binary.emit (listing a sz b i z)) ∧
    AddressWire.Binary.read p (size i) (f.machine.run i raw (f.time i)).output =
      some (listing a sz b i z) :=
  roundtrip (printers a sz b) i z

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
