import CollectCleanup
import CollectPassBudget
import CollectVerified
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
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
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => p.secBytes*8
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth

/- Gate k is precisely the copy from reply bit k into the same
    bit of the requested bank row. -/
omit hu hc in
theorem cnot_at (k : Fin B) :
    (code a sz j i)[k.val]? = some (.legacy (.localGate
      (.cx (control a sz j k) (target a sz j i k)))) ∧
    control a sz j k ≠ target a sz j i k := by
  refine ⟨?_,disjoint a sz j i k k⟩
  rw [List.getElem?_eq_getElem (show k.val < (code a sz j i).length by
    rw [length]; exact k.isLt)]
  simp only [code,copy,List.getElem_map,List.getElem_finRange]
  rfl

open Figure5LimitedEncoding (bits)
local notation "m₀" => passPrinter a sz
local notation "xs" => pass a sz j z
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)
attribute [local irreducible] AddressWire.Bridge.exchange pool

/-- From a public packet to the physical digest loop. The mode changes the
    source of private replies. The printed gate sequence is the same. -/
theorem pass_verified :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz j t ∧
    raw.length ≤ passBits a sz j ∧
    (∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz j t) ∧
    (AddressWire.run xs).calls = 2*U ∧ (AddressWire.compile coin xs).queries = 0 ∧
    ∀ x : P,
      let initial := pad a sz j (Detector.link a sz j z x)
      let logged := E (clear p,digest z h,x)
      let actual := E (clear p,digest z (PrivateCoins.eval coin),x)
      Moves V₀ initial logged ∧ Moves V₀ logged initial ∧
      Moves V₁ initial actual ∧ Moves V₁ actual initial := by
  obtain ⟨done,enc,parsed,time,len,space⟩ := pass_budget a sz j z t
  obtain ⟨priv,pub⟩ := pass_queries a sz j z coin
  exact ⟨done,enc,parsed,time,len,space,priv,pub,pass_clean a sz j z h T coin⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
