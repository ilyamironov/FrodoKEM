import FeedCircuit
import FeedSweep
import FeedPacked
import RouteCorrect
import RouteRow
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

local notation "next₀" => step a j (caps:=caps) i
local notation "xs" => code a sz j i
local notation "dest" => bitOut a sz j

/-- Only the expansion seed field may change. In particular the row,
    the branch bit, both temporaries and all other work bits are restored. -/
theorem outside (x : board) (r : Fin (width a sz j+1)) (away : ∀ k, r ≠ dest k) :
    (E (next₀ x)).2.2 r = (E x).2.2 r := by
  revert away
  refine Fin.addCases (m:=N₀+K₀) (n:=D+1) ?_ ?_ r
  · intro t _
    simp only [label,pad,extend,Physical.Suffix.low]
  · intro t ht
    change (E (next₀ x)).2.2 (A t) = (E x).2.2 (A t)
    simp only [label,pad,read_board]
    exact unchanged a sz j z i x t (fun k h => ht k (congrArg A h))

theorem bit_change (x : board) (k : Fin (8*p.seedSEBytes)) :
    (E (next₀ x)).2.2 (dest k) =
      ((E x).2.2 (dest k) ^^ (((!(E x).2.2 (branch a sz j)) &&
        ((E x).2.2 (occupied a sz j i) && (E x).2.2 (hasSeed a sz j i))) &&
          (E x).2.2 (bitIn a sz j i k))) := by
  simp only [label,pad,bitOut,branch,occupied,hasSeed,bitIn,read_board]
  exact dst_change a sz j z i x k

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)

theorem logical (x : board) : Moves V₀ (E x) (E (next₀ x)) :=
  bundle_moves (good a sz j i) h T _ _
    (read_work _ _ _ _ _) (read_work _ _ _ _ _) rfl rfl
    (outside a sz j z i x) (bit_change a sz j z i x)

theorem seeded (x : board) : Moves V₁ (E x) (E (next₀ x)) := by
  rw [elementary_seeded _ (elementary a sz j i)]
  exact logical a sz j z i _ T x

theorem restore (x : board) :
    Moves V₀ (E (next₀ x)) (E x) ∧ Moves V₁ (E (next₀ x)) (E x) := by
  have log := logical a sz j z i h T (next₀ x)
  have phy := seeded a sz j z i T coin (next₀ x)
  rw [step_inv a j (caps:=caps) i x] at log phy
  exact ⟨log,phy⟩

theorem column (x : board) :
    prepared V₀ (pad a sz j (packed₀ x)) = Loader.vector (pad a sz j (packed₀ (next₀ x))) ∧
    prepared V₁ (pad a sz j (packed₀ x)) = Loader.vector (pad a sz j (packed₀ (next₀ x))) :=
  ⟨(logical a sz j z i h T x).column,(seeded a sz j z i T coin x).column⟩

def semantic := SynthScan.invert next₀ (step_inv a j (caps:=caps) i)
local notation "sem" => semantic a j (caps:=caps) i

/-- Both prior encodings and the two physical executions agree on a
    single typed action, including arbitrary superpositions on its image. -/
theorem along :
    Along packed₀ sem (Assembly.gate h T (SelectScan.feed a sz j z i)) ∧
    Along E sem (Assembly.gate h T (Route.feed a sz j z i)) ∧
    Along E sem V₀ ∧ Along E sem V₁ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s t eq x
    refine Eq.trans ?_ (eq (next₀ x))
    exact SelectScan.lift_at packed₀ (SelectScan.packed_inj a sz j z)
      next₀ (step_inv a j (caps:=caps) i) t x
  · intro s t eq x
    refine Eq.trans ?_ (eq (next₀ x))
    exact SelectScan.lift_at E (label_inj a sz j z)
      next₀ (step_inv a j (caps:=caps) i) t x
  · intro s t eq x
    exact ((restore a sz j z i h T coin x).1 t).trans (eq (next₀ x))
  · intro s t eq x
    exact ((restore a sz j z i h T coin x).2 t).trans (eq (next₀ x))


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
