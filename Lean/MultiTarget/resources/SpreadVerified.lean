import SpreadCorrect
import SpreadBudget
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool
local notation "reg" => AddressWire.Space p (width a sz j+1)

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "op₀" => code a sz j
local notation "V₀" => Assembly.gate h T (AddressWire.run op₀)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin op₀)
local notation "next₀" => step a j (caps:=caps)
local notation "sem" => semantic a j (caps:=caps)

/-- A single packet-independent list implements the typed local operation
    in both semantics. The same list undoes it, without widening the register. -/
theorem verified (fee : ℕ) :
    let machine := printer a sz
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode op₀ ∧
    AddressWire.Binary.parse p (width a sz j) raw = some op₀ ∧
    machine.machine.states + machine.time j + AddressWire.bill fee op₀ ≤ totalTime a sz j ∧
    raw.length ≤ binaryCap a sz j ∧
    (∀ k ≤ machine.time j, (sim k).space + raw.length + Storage.bits reg ≤ totalSpace a sz j) ∧
    Function.Injective E ∧ (∀ g ∈ op₀, MarkGate.Elementary g) ∧
    (AddressWire.run op₀).calls = 0 ∧ (AddressWire.compile coin op₀).queries = 0 ∧
    (op₀).length = gates p Q ∧ AddressWire.charge fee op₀ = gates p Q ∧
    Storage.bits reg ≤ registerCap a sz j ∧
    Along packed₀ sem (Assembly.gate h T (SelectScan.spread a sz j z)) ∧
    Along E sem V₀ ∧ Along E sem V₁ ∧
    ∀ x : board, Moves V₀ (pad a sz j (packed₀ x)) (pad a sz j (packed₀ (next₀ x))) ∧
      Moves V₁ (E x) (E (next₀ x)) ∧ Moves V₀ (E (next₀ x)) (E x) ∧
      Moves V₁ (E (next₀ x)) (E x) ∧
      ∀ r, (∀ k, r ≠ out a sz j k) → (E (next₀ x)).2.2 r = (E x).2.2 r := by
  obtain ⟨done,printed,parsed,time,bits,space⟩ := budget a sz j z fee
  obtain ⟨calls,queries⟩ := no_queries a sz j coin
  obtain ⟨len,charge,_,size⟩ := physical a sz j fee
  obtain ⟨orig,log,phy⟩ := along a sz j z h T coin
  refine ⟨done,printed,parsed,time,bits,space,label_inj a sz j z,elementary a sz j,
    calls,queries,len,charge,size,orig,log,phy,fun x => ?_⟩
  obtain ⟨undo,undo'⟩ := restore a sz j z h T coin x
  exact ⟨logical a sz j z h T x,seeded a sz j z T coin x,undo,undo',
    untouched a sz j z x⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
