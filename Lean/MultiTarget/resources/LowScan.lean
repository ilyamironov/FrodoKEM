import LowPass
import LowGather

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth

local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "src₀" => SynthScan.seeds rs
local notation "E" => SelectScan.packed a sz j z
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "bankLabel" => fun (b : Bank p U) (x : P) => E (clear p,b,x)
local notation "flags₀" => SelectScan.flags a j z

attribute [local irreducible] AddressWire.Bridge.exchange

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "seed₀" => PrivateCoins.eval coin
local notation "V₀" => fun xs => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => fun xs => Shared.Circuit.run T (AddressWire.compile coin xs)
local notation "fwd" => CopyKey.pass a sz j z ++ Scan.gather a sz j z
local notation "back" => Scan.gather a sz j z ++ CopyKey.pass a sz j z

/-- Fill the digest bank before gathering flags. The reverse traversal
    restores the old flags before erasing the bank. Both stages preserve
    the expansion answer and stack, and the ports return to idle. -/
theorem scan_bridge (answer : Val (addressWidth p) → Bool) (x : Y) (old : Bits M) :
    let state := fun b bits => bankLabel b ((SynthScan.idle p,bits),answer,x)
    let new := fun b => QROM.wordXor old (SynthScan.hit src₀ (flags₀ b) T x)
    let initial := state (Free.blank p U) old
    let logged := state (digest z h) (new (digest z h))
    let actual := state (digest z seed₀) (new (digest z seed₀))
    Moves (V₀ fwd) initial logged ∧ Moves (V₀ back) logged initial ∧
    Moves (V₁ fwd) initial actual ∧ Moves (V₁ back) actual initial := by
  obtain ⟨load,erase,load',erase'⟩ :=
    CopyKey.pass_clean a sz j z h T coin ((SynthScan.idle p,old),answer,x)
  obtain ⟨scan,undo⟩ :=
    (Scan.gather_clean a sz j z h T coin (digest z h) answer x old).1
  obtain ⟨scan',undo'⟩ :=
    (Scan.gather_clean a sz j z h T coin (digest z seed₀) answer x old).2
  dsimp only
  rw [AddressWire.run_append,AddressWire.run_append,
    AddressWire.compile_append,AddressWire.compile_append]
  exact ⟨load.next scan,undo.next erase,load'.next scan',undo'.next erase'⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
