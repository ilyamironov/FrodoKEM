import MarkInvoice
import MarkSlot
import MarkBoardSize

/-! The single-slot marker on the explicit operand layout. The binary
printer does not see any quantum input. Every gate is elementary, and
every slot and every seed use the same list. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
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
local notation "n₀" => dataBits p U
local notation "k" => scratchBits p U
local notation "ins" => rowInputs a j z
local notation "g" => emit p U

local notation "pins₀" => laneData a j z i
variable (h : Tape p) (T : Table p)
local notation "logical" => Assembly.gate h T (AddressWire.run g)
variable {t : ℕ} (coin : Coins p t)
local notation "physical" => Shared.Circuit.run T (AddressWire.compile coin g)
local notation "packed₀" => SelectScan.packed a sz j z
local notation "encode₀" => encode a j (caps:=caps) i n₀ k pins₀
local notation "sem" => semantic a j z i
local notation "m₀" => Uniform.packetPrinter p (test p) sz

/-- The marker's action on all inputs, together with the exact printed
list. The flag under test may contain either bit on entry. -/
theorem verified (bus : AddressWire.Bus p) (r : Header p) :
    let m := m₀
    let raw := (m.machine.run j (serial true z) (m.time j)).output
    AddressWire.Binary.parse p (n₀+k) raw = some g ∧
    (∀ op ∈ g, MarkGate.Elementary op) ∧
    (AddressWire.run g).calls = 0 ∧ (AddressWire.compile coin g).queries = 0 ∧
    Function.Injective packed₀ ∧ Function.Injective (encode₀ bus r) ∧
    Along packed₀ sem (Assembly.gate h T (SelectScan.mark a sz j z i)) ∧
    Along (encode₀ bus r) sem (act (fun _ : board => logical)) ∧
    Along (encode₀ bus r) sem (act (fun _ : board => physical)) :=
  ⟨(printed p sz j z).2.2.1,elementary p U,(no_queries p U coin).1,(no_queries p U coin).2,
   slot a sz j z i h T coin bus r⟩

/-- A second application restores the original full board, including the
target flag. The same is true for a seeded gate evaluation. -/
theorem restore (bus : AddressWire.Bus p) (r : Header p) (x : board) :
    let e := encode₀ bus r
    let y := step a j z i x
    Moves (act (fun _ : board => logical)) (e y) (e x) ∧
    Moves (act (fun _ : board => physical)) (e y) (e x) := by
  have move := column a j z i h T coin bus r (step a j z i x)
  rw [step_inv a j z i x] at move
  exact move

def totalSpace := space p sz j + laneQubits p (placeWidth a sz j) 0

/-- This accounts for the whole typed board while printing and executing
one marked slot. The current output listing may coexist with the printer. -/
theorem budget (fee : ℕ) :
    let m := m₀
    let run := m.machine.run j (serial true z)
    let raw := (run (m.time j)).output
    m.machine.states + m.time j + AddressWire.bill fee g ≤ time p sz j ∧
    raw.length ≤ bitLength p U ∧
    (g).length ≤ gates p U ∧
    ∀ s ≤ m.time j, (run s).space + raw.length +
      Storage.bits (board × AddressWire.Space p (width p U)) ≤ totalSpace a sz j := by
  obtain ⟨_,_,_,_,room⟩ := Uniform.packet_emitted p (test p) sz j z
  have len := (printed p sz j z).2.2.2
  refine ⟨(invoice p sz j z fee).1,len,(Mark.physical p U fee).1,?_⟩
  intro s hs
  have usage := slot_qubits a sz j z
  have q : pinQubits p U (formula p U).size ≤ qubits p U := by
    unfold qubits pinQubits laneQubits
    have := size_bound p U
    gcongr
  refine (Nat.add_le_add (Nat.add_le_add (room s hs) len)
    (usage.trans (Nat.add_le_add_left q _))).trans ?_
  unfold totalSpace space
  omega

/-- Count a fresh print for every forward and inverse occurrence if code
is not retained across slots. The block reuses one workspace. -/
def markerTime := 2*M*time p sz j

omit hu hc in
theorem uniform :
    Poly (time p sz) ∧ Poly (totalSpace a sz) ∧ Poly (markerTime a sz) ∧
    Poly (fun n => gates p (users n)) ∧ Poly (fun n => bitLength p (users n)) := by
  obtain ⟨tm,sp,_,gt,_,bl⟩ := polynomial p sz
  have q := a.uniform.polynomial
  have slots := ((Poly.const 2).mul (q.add q)).add (Poly.const 2)
  exact ⟨tm,sp.add (retained_poly a sz),((Poly.const 2).mul slots).mul tm,gt,bl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
