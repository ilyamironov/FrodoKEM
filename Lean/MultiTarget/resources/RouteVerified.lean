import RouteCorrect
import RouteInvoice
import RouteRow
import RouteExamples
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! The gate list recovered from the public packet acts on the actual
packed common register with a clean prefix. The embedding, unlike the
slot chosen by the printer, is independent of the row index. -/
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
local notation "data₀" => laneData a j z i
local notation "sig" => flag a sz j i
local notation "taps" => wire a sz j i
attribute [local irreducible] placeWidth

local notation "E" => label a sz j z
local notation "op₀" => code a sz j z i
local notation "sem" => semantic a j z i
local notation "next₀" => step a j z i
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run op₀)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin op₀)


/-- Both runs start with only the packed scan board and zeros. The
output wire is the original flag. There are no data-dependent program
inputs and the same elementary list works for every oracle and seed. -/
theorem verified (fee : ℕ) :
    let machine := atSlot a sz i.val
    let raw := (machine.machine.run j (serial true z) (machine.time j)).output
    AddressWire.Binary.parse p (width a sz j) raw = some op₀ ∧
    Function.Injective E ∧
    (∀ g ∈ op₀, MarkGate.Elementary g) ∧
    (AddressWire.run op₀).calls = 0 ∧ (AddressWire.compile coin op₀).queries = 0 ∧
    AddressWire.charge fee op₀ = (op₀).length ∧ (op₀).length ≤ gateCap p U ∧
    Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ registerCap a sz j ∧
    Along packed₀ sem (Assembly.gate h T (SelectScan.mark a sz j z i)) ∧
    Along E sem V₀ ∧ Along E sem V₁ ∧
    ∀ x : board, Moves V₀ (pad a sz j (packed₀ x)) (pad a sz j (packed₀ (next₀ x))) ∧
      Moves V₁ (E x) (E (next₀ x)) ∧ Moves V₀ (E (next₀ x)) (E x) ∧
      Moves V₁ (E (next₀ x)) (E x) := by
  obtain ⟨calls,queries⟩ := no_queries a sz j z i coin
  obtain ⟨len,charge,_,reg⟩ := physical a sz j z i fee
  obtain ⟨orig,log,phy⟩ := along a sz j z i h T coin
  exact ⟨atSlot_printed a sz j z i,label_inj a sz j z,elementary a sz j z i,
    calls,queries,charge,len,reg,orig,log,phy,fun x =>
      ⟨logical a sz j z i h T x,seeded a sz j z i T coin x,restore a sz j z i h T coin x⟩⟩

/-- The full marker traversal has a closed uniform printer. Printing
fresh code for both visits still costs polynomial time. -/
theorem uniform :
    Poly (width a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun n => gateCap p (users n)) ∧ Poly (binaryCap a sz) ∧
    Poly (printer a sz).time ∧ Poly (clock a sz) ∧
    Poly (allBits a sz) ∧ Poly (fun n => allTime a sz n) ∧
    Poly (fun n => allSpace a sz n) ∧ Poly (fun n => 2 * allTime a sz n) := by
  obtain ⟨w,r,g,b⟩ := dimensions a sz
  exact ⟨w,r,g,b,(printer a sz).polynomial,clock_poly a sz,all_poly a sz⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
