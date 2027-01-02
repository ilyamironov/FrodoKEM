import LowClean
import LowLoad
import LowCircuit
import RouteCorrect
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

def code := load a sz j z i ++ mark (circuit a sz j i) ++ load a sz j z i

theorem code_elementary : ∀ g ∈ code a sz j z i, MarkGate.Elementary g := by
  intro g hg
  simp only [code,List.mem_append] at hg
  rcases hg with (e|e)|e
  · exact load_elementary a sz j z i g e
  · exact mark_elementary _ g e
  · exact load_elementary a sz j z i g e

local notation "pack" => SelectScan.packed a sz j z
local notation "payload" => Route.copyBits a j z i
local notation "mid" => Low.loaded a sz j z i
local notation "step₀" => Mark.step a j z i
local notation "xs" => code a sz j z i
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)

theorem core_moves (x : board₀) :
    Moves (Assembly.gate h T (AddressWire.run (mark (circuit a sz j i))))
      (mid x) (mid (step₀ x)) := by
  have view : (mid x).2.2 ∘ (circuit a sz j i).input =
      payload x ∘ source U (J:=Pin p) := funext (loaded_src a sz j z i x)
  have eq : (formula p U).eval (payload x ∘ source U) =
      SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2 :=
    Mark.slot_hit a j z i x.2.1 x.2.2.2.2 x.2.2.1.1.2
  have mv := mark_moves (circuit a sz j i) h T (mid x)
    (loaded_memo a sz j z i x) (loaded_tmp a sz j z i x)
  rw [view,eq] at mv
  rw [loaded_step]
  exact mv

/-- No prefix is added to the register. All selector scratch is restored. -/
theorem logical (x : board₀) :
    Moves (Assembly.gate h T (AddressWire.run xs)) (pack x) (pack (step₀ x)) := by
  rw [code,AddressWire.run_append,AddressWire.run_append]
  exact ((load_moves a sz j z i h T x).next (core_moves a sz j z i h T x)).next
    (clean_moves a sz j z i h T (step₀ x))

theorem seeded (x : board₀) :
    Moves ((AddressWire.compile coin xs).run T) (pack x) (pack (step₀ x)) := by
  rw [Route.elementary_seeded _ (code_elementary a sz j z i)]
  exact logical a sz j z i _ T x

theorem restore (x : board₀) :
    Moves (Assembly.gate h T (AddressWire.run xs)) (pack (step₀ x)) (pack x) ∧
    Moves ((AddressWire.compile coin xs).run T) (pack (step₀ x)) (pack x) := by
  have l := logical a sz j z i h T (step₀ x)
  have s := seeded a sz j z i T coin (step₀ x)
  rw [Mark.step_inv] at l s
  exact ⟨l,s⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
