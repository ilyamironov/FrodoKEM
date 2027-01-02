import FeedVerified
import FeedScanBudget
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
set_option maxHeartbeats 700000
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
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => 8*p.seedSEBytes
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth

local notation "src₀" => SynthScan.seeds (Coherent.Synth.bankRows p W U Q k₀ ℓ)
local notation "flags₀" => SelectScan.flags a j z
local notation "xs" => gather a sz j z
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)
attribute [local irreducible] AddressWire.Bridge.exchange pool

/-- From a serialized public packet to the flat scan, with both query
    and execution charges. Each row contains two actual seed transfers,
    two expansion operations and one marker. -/
theorem scan_verified (fee : ℕ) :
    let machine := scanPrinter a sz
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + AddressWire.bill fee xs ≤ totalTime a sz j ∧
    raw.length ≤ scanBits a sz j ∧
    (∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ totalSpace a sz j) ∧
    (AddressWire.run xs).calls = 0 ∧ (AddressWire.compile coin xs).queries = 2*M ∧
    ∀ (b : Bank p U) (answer : Val (addressWidth p) → Bool) (x : Y) (old : Bits M),
      let state := fun bits => E (clear p,b,(SynthScan.idle p,bits),answer,x)
      let new := QROM.wordXor old (SynthScan.hit src₀ (flags₀ b) T x)
      (Moves V₀ (state old) (state new) ∧ Moves V₀ (state new) (state old)) ∧
      (Moves V₁ (state old) (state new) ∧ Moves V₁ (state new) (state old)) := by
  obtain ⟨done,enc,parsed,time,bits,space⟩ := scan_budget a sz j z fee
  obtain ⟨priv,pub⟩ := gather_queries a sz j z coin
  exact ⟨done,enc,parsed,time,bits,space,priv,pub,gather_clean a sz j z h T coin⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
