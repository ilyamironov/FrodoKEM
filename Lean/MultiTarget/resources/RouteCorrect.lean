import RouteAction
import RouteLift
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


theorem seeded (x : board) : Moves V₁ (E x) (E (next₀ x)) := by
  rw [elementary_seeded _ (elementary a sz j z i)]
  exact logical a sz j z i _ T x

theorem restore (x : board) :
    Moves V₀ (E (next₀ x)) (E x) ∧ Moves V₁ (E (next₀ x)) (E x) := by
  have forward := logical a sz j z i h T (next₀ x)
  have physical := seeded a sz j z i T coin (next₀ x)
  rw [step_inv a j z i x] at forward physical
  exact ⟨forward,physical⟩

/-- A common input and output boundary for any occurrence in the scan.
No individual slot is baked into the encoding. -/
def fragment : AddressWire.Fragment E (.block (.fixed sem)) where
  code := op₀
  logical h T := by
    intro s t eq x
    have col := logical a sz j z i h T (next₀ x) t
    rw [step_inv a j z i x] at col
    exact col.trans (eq (next₀ x))
  physical c T := by
    intro s t eq x
    have col := seeded a sz j z i T c (next₀ x) t
    rw [step_inv a j z i x] at col
    exact col.trans (eq (next₀ x))

theorem along :
    Along packed₀ sem (Assembly.gate h T (SelectScan.mark a sz j z i)) ∧
    Along E sem V₀ ∧ Along E sem V₁ :=
  ⟨packed_along a sz j z i h T,(fragment a sz j z i).logical h T,
    (fragment a sz j z i).physical coin T⟩

/-- Whole columns at the physical packed-register interface, with both
operand and arithmetic workspace restored. -/
theorem column (x : board) :
    prepared V₀ (pad a sz j (packed₀ x)) = Loader.vector (pad a sz j (packed₀ (next₀ x))) ∧
    prepared V₁ (pad a sz j (packed₀ x)) = Loader.vector (pad a sz j (packed₀ (next₀ x))) :=
  ⟨(logical a sz j z i h T x).column,(seeded a sz j z i T coin x).column⟩

/-- State explicitly which wire changes. Even the old value of the
target can be arbitrary. -/
theorem footprint (x : board) :
    let y := E x
    let delta := SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2
    E (next₀ x) = (y.1,y.2.1,put y.2.2 (boardAt N₀ K₀ sig) delta) := by
  simp only [label,pad,packed_step]
  exact Prod.ext rfl (Prod.ext rfl (write_board K₀ (fun _ : Fin N₀ => false) (packed₀ x) sig
    (SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2)).symm)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
