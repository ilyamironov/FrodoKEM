import FreeScriptSelector
import SynthReaderMonitor
namespace Frodo.Security.SeedOnly.UniformGate.Free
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
open Coherent.Synth (Hardware dummy)
variable {p : Profile} {R I K : Type} [Fintype R] [Fintype I] [Fintype K]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (k : ℕ) (hk : SynthField.need p (widths j) ≤ k)
    (zero : R)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "P" => Hardware p W U Q k ℓ
local notation "D" => R × FreeDetect.Port p × P
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
open SynthReader.Selector (Phase pass)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open BitSparse.Packed (reserveSize)
local notation "n₀" => 2*Q
local notation "N" => wires p W U cap Q (2*Q)
local notation "S" => Register p N
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "ι" => Prod.mk (initial p N)

namespace Indexed

def choose (f : Program p D) (b : Phase Q) (i : ℕ) : Program p (S × D) :=
  if hi : i < 4*Q then
    (fetch W n₀ Q k ℓ le_rfl z ops fit b ⟨i,hi⟩ f).getD nop
  else nop

def allTicks (f : Program p D) (b : Phase Q) :=
  cascade (choose a j cap z k f b) (4*Q)

theorem ticks_ok (f : Program p D) (b : Phase Q) :
    Same ι (sweep a j cap z k f (SynthReader.Selector.pass b)) (allTicks a j cap z k f b) := by
  refine Same.pass (dispatch a j cap z k f (SynthReader.Selector.pass b)) (choose a j cap z k f b) _ ?_
  intro i hi
  rw [choose,dite_eq_left hi]
  exact fetch_ok W n₀ Q k ℓ le_rfl z ops fit b ⟨i,hi⟩ f

def test (R : Type) [Fintype R] (i : Fin (SynthReader.Detector.count Q)) :
    Program p (S × R × FreeDetect.Port p × P) :=
  let g := FreeDetect.fetched W Q (reserveSize p W Q k) z ops fit i
  (((g.map (FreeDetect.widen a j cap k)).getD nop).reserve R).reserve S

theorem test_ok (R : Type) [Fintype R] (i : Fin (SynthReader.Detector.count Q)) :
    Same ι ((FreeDetect.inspect a j cap z k (SynthReader.Detector.index i)).reserve R)
      (test a j cap z k R i) := by
  dsimp only [test]
  rw [FreeDetect.fetch_inspect]
  exact Same.reserve _ _

theorem probe_ok (R : Type) [Fintype R] (i : Fin (Q+Q)) :
    Same ι ((FreeDetect.inspect a j cap z k (some i.val)).reserve R)
      (test a j cap z k R i.castSucc) := by
  have ok := test_ok a j cap z k R i.castSucc
  rw [SynthReader.Detector.index,Fin.val_castSucc,ite_eq_left i.isLt] at ok
  exact ok

theorem terminal_ok (R : Type) [Fintype R] :
    Same ι ((FreeDetect.inspect a j cap z k none).reserve R)
      (test a j cap z k R (Fin.last (Q+Q))) := by
  have ok := test_ok a j cap z k R (Fin.last (Q+Q))
  rw [SynthReader.Detector.index,Fin.val_last,ite_eq_right (Nat.lt_irrefl _)] at ok
  exact ok

def start (f : Program p D) : Program p (S × D) :=
  let g := (SynthReader.Monitor.initCircuit p W U Q k ℓ).getD (.fixed (LinearIsometryEquiv.refl ℂ _))
  .seq ((publicPart R g).reserve S) (allTicks a j cap z k f (.inl 0))

theorem start_ok (f : Program p D) :
    Same ι (assemble a j cap z k zero f).boot (start a j cap z k f) := by
  unfold start
  rw [SynthReader.Monitor.initCircuit_eq]
  exact (Same.reserve (publicPart R (Coherent.Synth.initCircuit p W U Q k ℓ)) (initial p N)).pair
    (ticks_ok a j cap z k f (.inl 0))

def mark (R : Type) [Fintype R] : Finset (S × R × FreeDetect.Port p × P) :=
  Finset.univ.filter (fun x => x.2.2.2 ∈ Coherent.Synth.mark p W U cap Q k)

theorem mark_ok (x : D) : (initial p N,x) ∈ mark a j cap k R ↔
    x ∈ viewMark R (Coherent.Synth.mark p W U cap Q k) := by
  simp only [mark,viewMark,Finset.mem_filter,Finset.mem_univ,true_and]

def sample (f : Program p D) (i : Fin (Q+Q)) : Assembly.Cell p (S × D) :=
  ⟨allTicks a j cap z k f (.inr (.inl i)), test a j cap z k R i.castSucc,
    allTicks a j cap z k f (.inr (.inr i)), mark a j cap k R⟩

end Indexed

/-- Parsed startup, load/unload pairs for every boot and probe tick,
and the indexed detector on all probe and terminal paths. The selector
workspace uses a common public upper bound independent of the packet. -/
def indexed (f : Program p D) : Assembly.Script p (S × D) where
  initial := (initial p N,(assemble a j cap z k zero f).initial)
  boot := Indexed.start a j cap z k f
  cells := List.ofFn (Indexed.sample a j cap z k f)
  decide := Indexed.test a j cap z k R (Fin.last (Q+Q))
  event := Indexed.mark a j cap k R

local notation "base" => assemble a j cap z k zero
local notation "parsed" => indexed a j cap z k zero

theorem indexed_ok (f : Program p D) (h : Tape p) (T : Table p) :
    SynthTransport.Rel h T ι (base f) (parsed f) := by
  refine ⟨rfl,(Indexed.start_ok a j cap z k zero f).link h T,?_,
    (Indexed.terminal_ok a j cap z k R).link h T,Indexed.mark_ok a j cap k⟩
  exact SynthTransport.cells_ofFn (cell a j cap z k f) (Indexed.sample a j cap z k f)
    (fun i => ⟨(Indexed.ticks_ok a j cap z k f (.inr (.inl i))).link h T,
      (Indexed.probe_ok a j cap z k R i).link h T,
      (Indexed.ticks_ok a j cap z k f (.inr (.inr i))).link h T,Indexed.mark_ok a j cap k⟩)

theorem indexed_weight (f : Program p D) (v x y : ℕ) :
    (((parsed f).compile (Q+Q)).program.weighted v x y) =
      (((base f).compile (Q+Q)).program.weighted v x y) := by
  have boot : (parsed f).boot.weighted v x y = (base f).boot.weighted v x y :=
    (Indexed.start_ok a j cap z k zero f).weight v x y
  have last : (parsed f).decide.weighted v x y = (base f).decide.weighted v x y :=
    (Indexed.terminal_ok a j cap z k R).weight v x y
  have costs (i : Fin (Q+Q)) :
      Assembly.Cell.cost v x y (Indexed.sample a j cap z k f i) =
      Assembly.Cell.cost v x y (cell a j cap z k f i) :=
    congrArg₂ Nat.add (congrArg₂ Nat.add
      ((Indexed.ticks_ok a j cap z k f (.inr (.inl i))).weight v x y)
      (congrArg (2*·) ((Indexed.probe_ok a j cap z k R i).weight v x y)))
      ((Indexed.ticks_ok a j cap z k f (.inr (.inr i))).weight v x y)
  have rows : (parsed f).cells.map (Assembly.Cell.cost v x y) =
      (base f).cells.map (Assembly.Cell.cost v x y) := by
    change (List.ofFn _).map _ = (List.ofFn _).map _
    rw [List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext costs)
  rw [Assembly.Script.compile_cost,Assembly.Script.compile_cost,boot,last,rows,
    show (parsed f).cells.length = Q+Q from List.length_ofFn,
    show (base f).cells.length = Q+Q from List.length_ofFn]

end
end Frodo.Security.SeedOnly.UniformGate.Free
