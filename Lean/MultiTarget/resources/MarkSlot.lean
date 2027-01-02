import MarkBridge
import MarkCircuit

/-! The elementary circuit on each actual scan slot, in both modes.
The data and flag are separated from the unchanged part of the board. -/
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

def laneData (b : Bank p U) (x : Y) (ans : Bits (rowBits p)) : Bits n₀ :=
  data (ins b x i ans)

local notation "pins₀" => laneData a j z i
variable (h : Tape p) (T : Table p)
local notation "logical" => Assembly.gate h T (AddressWire.run g)
variable {t : ℕ} (coin : Coins p t)
local notation "physical" => Shared.Circuit.run T (AddressWire.compile coin g)
local notation "packed₀" => SelectScan.packed a sz j z
local notation "encode₀" => encode a j (caps:=caps) i n₀ k pins₀
local notation "sem" => semantic a j z i

theorem slot_hit (b : Bank p U) (x : Y) (ans : Bits (rowBits p)) :
    hit (ins b x i ans) = SelectScan.flags a j z b x i ans :=
  Bool.eq_iff_iff.mpr ((hit_iff _).trans (flags_iff a j z b x i ans).symm)

theorem lane : LaneOK a j z i n₀ k logical pins₀ := by
  intro b x ans d bus r
  rw [← slot_hit]
  exact moves h T bus r (ins b x i ans) d

theorem lane_seeded : LaneOK a j z i n₀ k physical pins₀ := by
  erw [seeded T coin U]
  exact lane a j z i _ T

/-- Pair the actual code with the existing mark through their common
typed action. The two encodings are injective, with a separate address
register for the gate implementation. -/
theorem slot (bus : AddressWire.Bus p) (r : Header p) :
    Function.Injective packed₀ ∧ Function.Injective (encode₀ bus r) ∧
    Along packed₀ sem (Assembly.gate h T (SelectScan.mark a sz j z i)) ∧
    Along (encode₀ bus r) sem (act (fun _ : board => logical)) ∧
    Along (encode₀ bus r) sem (act (fun _ : board => physical)) := by
  obtain ⟨inj,inj',spec,one⟩ := bridge a sz j z i n₀ k _ pins₀ (lane a j z i h T) h T bus r
  exact ⟨inj,inj',spec,one,
    (bridge a sz j z i n₀ k _ pins₀ (lane_seeded a j z i T coin) h T bus r).2.2.2⟩

/-- In particular the whole basis column, including the untouched flags,
is reproduced without any promise on the old target bit. -/
theorem column (bus : AddressWire.Bus p) (r : Header p) (x : board) :
    Moves (act (fun _ : board => logical)) (encode₀ bus r x)
      (encode₀ bus r (step a j z i x)) ∧
    Moves (act (fun _ : board => physical)) (encode₀ bus r x)
      (encode₀ bus r (step a j z i x)) :=
  ⟨lane_moves a j z i n₀ k _ pins₀ (lane a j z i h T) bus r x,
   lane_moves a j z i n₀ k _ pins₀ (lane_seeded a j z i T coin) bus r x⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
