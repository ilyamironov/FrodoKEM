import FreeDetectMove
import FreeDetectBoard
import SynthMonitor

/-! An indexed detector on the same register as the private-independent
instruction interpreter. Only the semantic proof takes the coefficient
vector. The two physical queries to the answer bus replace its word-level
Horner oracle and leave the borrowed port clear. -/
namespace Frodo.Security.SeedOnly.UniformGate.FreeDetect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware hold dummy)
open BitSparse.Packed (reserveSize)
variable {p : Profile} {w n q d k u c : ℕ}
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    (k : ℕ) (idx : Option ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "S" => reserveSize p W Q k
local notation "L" => WideRead.Board.reserve p W U cap Q
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "view" => WideRead.Board.view p W U cap Q S
local notation "P" => Hardware p W U Q k L
local notation "D" => Val (addressWidth p) → Bool
local notation "C" => SynthScan.Scratch p (2*(Q+Q)+2)
local notation "F" => Coherent.Word (Coherent.Pins.Code p W U Q)
local notation "B" => QROM.Word (rowBits p)
local notation "N" => WideRead.Board.width p W U cap Q S + 1

def widen (r : Program p (Port p × Register p N)) : Program p (Port p × P) :=
  Free.keep C (Free.keep D (Free.keep F (Free.keep B (transfer view r))))

def inspect : Program p (Port p × P) :=
  widen a j cap k (board W Q S z ops fit idx)

theorem fetch_inspect (i : Fin (SynthReader.Detector.count Q)) :
    (fetched W Q S z ops fit i).map (widen a j cap k) =
      some (inspect a j cap z k (SynthReader.Detector.index i)) := by
  rw [fetched_ok]
  rfl

theorem inspect_price (v x y : ℕ) :
    (inspect a j cap z k idx).weighted v x y =
      (board W Q S z ops fit idx).weighted v x y := by
  rw [inspect,widen,keep_price,keep_price,keep_price,keep_price,transfer_price]

theorem inspect_calls : (inspect a j cap z k idx).calls = 2*U + 2 := by
  rw [Program.weighted_calls,inspect_price,← Program.weighted_calls,board_calls]

theorem inspect_queries (h : Tape p) :
    ((inspect a j cap z k idx).lower h).queries = 0 := by
  have hz := board_queries h W Q S z ops fit idx
  rw [Shared.Circuit.queries,Program.weighted_lower] at hz
  rw [Shared.Circuit.queries,Program.weighted_lower,inspect_price,hz]

theorem inspect_tape (h : Tape p) (T : Table p) :
    Along (ext p) (hold p W U Q k L (WideRead.Board.linked W U cap Q S z idx ops h T fit))
      (gate h T (inspect a j cap z k idx)) := by
  have t := transfer_along view _ h T _ (board_ok h T W Q S z ops fit idx)
  have t₁ := Free.keep_ok B _ h T (clear p) _ t
  have t₂ := Free.keep_ok F _ h T (clear p) _ t₁
  have t₃ := Free.keep_ok D _ h T (clear p) _ t₂
  exact Free.keep_ok C _ h T (clear p) _ t₃

theorem inspect_along {t : ℕ} (coin : Coins p t) (h : Tape p) (T : Table p)
    (he : PrivateCoins.eval coin = h) (ha : WidePort.answer coin = WidePort.specification h) :
    Along (ext p) ((Coherent.Synth.inspect a j cap z coin k idx).run T)
      (gate h T (inspect a j cap z k idx)) := by
  have eq : WideRead.Board.concrete W U cap Q S z idx ops (dummy p) fit coin =
      WideRead.Board.linked W U cap Q S z idx ops h T fit := by
    rw [WideRead.Board.concrete_independent _ _ _ _ _ _ _ _ (dummy p) T]
    unfold WideRead.Board.concrete WideRead.Board.physical WideRead.Board.linked
      WideRead.Board.read WidePort.tapeGate WidePort.privateGate
    rw [he,ha]
  unfold Coherent.Synth.inspect
  rw [eq]
  exact inspect_tape a j cap z k idx h T

end
end Frodo.Security.SeedOnly.UniformGate.FreeDetect
