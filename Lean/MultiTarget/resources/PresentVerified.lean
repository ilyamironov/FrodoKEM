import PresentSingle
import PresentInvoice
import PresentCorrect
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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
local notation "B" => Figure5LimitedEncoding.bits p
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth
local notation "op₀" => code a sz j z i
local notation "next₀" => SelectScan.present a j z i
local notation "sem" => semantic a j z i
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run op₀)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin op₀)

/-- A single printed list acts on every board in both modes. It restores
    every wire outside the address, including the borrowed workspace.
    No additional register space or oracle call is required. -/
theorem verified (fee : ℕ) :
    let machine := atUser a sz i.val
    let raw := (machine.machine.run j (serial true z) (machine.time j)).output
    AddressWire.Binary.parse p (width a sz j) raw = some op₀ ∧
    Function.Injective E ∧ (∀ g ∈ op₀, MarkGate.Elementary g) ∧
    (AddressWire.run op₀).calls = 0 ∧ (AddressWire.compile coin op₀).queries = 0 ∧
    (op₀).length = 24*B+12+3*weight (delta z i) ∧
    (op₀).length ≤ gates p ∧ AddressWire.charge fee op₀ ≤ gates p ∧
    Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ registerCap a sz j ∧
    Along packed₀ sem (SelectScan.lift packed₀ (SelectScan.packed_inj a sz j z)
      next₀ (SelectScan.present_inv a j z i)) ∧
    Along E sem (SelectScan.lift E (label_inj a sz j z) next₀ (SelectScan.present_inv a j z i)) ∧
    Along E sem V₀ ∧ Along E sem V₁ ∧
    ∀ x : board, Moves V₀ (pad a sz j (packed₀ x)) (pad a sz j (packed₀ (next₀ x))) ∧
      Moves V₁ (E x) (E (next₀ x)) ∧ Moves V₀ (E (next₀ x)) (E x) ∧
      Moves V₁ (E (next₀ x)) (E x) ∧
      ∀ r, (∀ k, r ≠ addr a sz j k) → (E (next₀ x)).2.2 r = (E x).2.2 r := by
  obtain ⟨calls,queries⟩ := no_queries a sz j z i coin
  obtain ⟨len,charge,_,reg⟩ := physical a sz j z i fee
  obtain ⟨orig,ext,log,phy⟩ := along a sz j z i h T coin
  refine ⟨atUser_printed a sz j z i,label_inj a sz j z,elementary a sz j z i,
    calls,queries,length a sz j z i,len,charge,reg,orig,ext,log,phy,fun x => ?_⟩
  obtain ⟨undo,undo'⟩ := restore a sz j z i h T coin x
  exact ⟨logical a sz j z i h T x,seeded a sz j z i T coin x,undo,undo',
    untouched a sz j z i x⟩

/-- A full pass lists each user once. Each fetch invokes present twice,
    so even two fresh listings per traversal cost polynomial time. -/
theorem uniform :
    Poly (width a sz) ∧ Poly (registerCap a sz) ∧ Poly (binaryCap a sz) ∧
    Poly (printer a sz).time ∧ Poly (clock a sz) ∧
    Poly (allBits a sz) ∧ Poly (fun n => allTime a sz n) ∧
    Poly (fun n => allSpace a sz n) ∧ Poly (fun n => 2 * allTime a sz n) := by
  obtain ⟨w,r,_,b⟩ := dimensions a sz
  exact ⟨w,r,b,(printer a sz).polynomial,clock_poly a sz,all_poly a sz⟩



end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
