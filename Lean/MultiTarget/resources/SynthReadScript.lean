import SynthMachine
import SynthReadPass
import SynthReaderMonitor
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize)
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "J" => Coherent.Space p W Q k ℓ
local notation "P" => Hardware p W U Q k ℓ
local notation "C" => SynthScan.Scratch p (2*(Q+Q)+2)
local notation "D" => Val (addressWidth p) → Bool
local notation "emb" => place (p:=p) (u:=U) W Q k ℓ
local notation "mp" => place_inj (p:=p) (u:=U) W Q k ℓ
open SynthReader.Selector (Phase pass)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Physical.HeaderGate (Along)
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "stage" => Routed.Joint.programs a j cap z (fun _ => Stage.blank p) (dummy p)
local notation "n₀" => Routed.Joint.Run.height stage
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q n₀
local notation "S₀" => Register p N
local notation "ι" => (fun x : P => (initial p N,x))
local notation "A" => S₀ × P
local notation "src" => script cx ok a j cap z coin k hk
local notation "blk" => whole cx ok a j cap z coin k hk
local notation "test" => SynthReader.Monitor.inspect a j cap z coin k
local notation "flag" => mark p W U cap Q k

def readySet := Finset.univ.filter fun x : A => x.2 ∈ flag

def beginPass : Shared.Circuit p A :=
  .seq (((SynthReader.Monitor.initCircuit p W U Q k ℓ).getD nop).reserve S₀)
    (blk (.inl 0))

def check (i : Fin (Q+Q)) : Shared.Circuit p A :=
  ((test i.castSucc).getD nop).reserve S₀

def endPass : Shared.Circuit p A :=
  ((test (Fin.last (Q+Q))).getD nop).reserve S₀

def gateCell (i : Fin (Q+Q)) : Assembly.Cell p A :=
  ⟨.block (blk (.inr (.inl i))),.block (check a j cap z coin k i),
   .block (blk (.inr (.inr i))),readySet a j cap z k⟩

def parsed : Assembly.Script p A where
  initial := ι (src).initial
  boot := .block (beginPass cx ok a j cap z coin k hk)
  cells := List.ofFn (gateCell cx ok a j cap z coin k hk)
  decide := .block (endPass a j cap z coin k)
  event := readySet a j cap z k

theorem begin_ok :
    Match ι (.seq (initCircuit p W U Q k ℓ) (blockFor cx ok a j cap z coin k ℓ hk .boot))
      (beginPass cx ok a j cap z coin k hk) := by
  rw [beginPass,SynthReader.Monitor.initCircuit_eq]
  exact seq (inactive _ _) (run cx ok a j cap z coin k hk (.inl 0))

theorem check_ok (i : Fin (Q+Q)) :
    Match ι (inspect a j cap z coin k (some i.val)) (check a j cap z coin k i) := by
  rw [check,SynthReader.Monitor.probe_eq]
  exact inactive _ _

theorem end_ok :
    Match ι (inspect a j cap z coin k none) (endPass a j cap z coin k) := by
  rw [endPass,SynthReader.Monitor.terminal_eq]
  exact inactive _ _

theorem ready_ok (x : P) : ι x ∈ readySet a j cap z k ↔ x ∈ flag := by
  simp [readySet]

local notation "read" => parsed cx ok a j cap z coin k hk

def monitorAt := ((read).compile (Q+Q)).atTape (fun _ => Stage.blank p)

theorem charge (x y : ℕ) :
    (monitorAt cx ok a j cap z coin k hk).code.charge x y =
      (machine cx ok a j cap z coin k hk).code.charge x y := by
  have cell_price (i : Fin (Q+Q)) :
      Assembly.Cell.cost y x y (gateCell cx ok a j cap z coin k hk i) =
      Assembly.Cell.cost y x y (cells cx ok a j cap z coin k hk i) :=
    congrArg₂ Nat.add (congrArg₂ Nat.add
      ((run cx ok a j cap z coin k hk (.inr (.inl i))).price x y)
      (congrArg (2*·) ((check_ok a j cap z coin k i).price x y)))
      ((run cx ok a j cap z coin k hk (.inr (.inr i))).price x y)
  change (((read).compile (Q+Q)).program.lower (fun _ => Stage.blank p)).charge x y =
    (((src).compile (Q+Q)).program.lower (fun _ => Stage.blank p)).charge x y
  have boot : (read).boot.weighted y x y = (src).boot.weighted y x y :=
    (begin_ok cx ok a j cap z coin k hk).price x y
  have last : (read).decide.weighted y x y = (src).decide.weighted y x y :=
    (end_ok a j cap z coin k).price x y
  rw [Program.weighted_lower,Program.weighted_lower,Assembly.Script.compile_cost,
    Assembly.Script.compile_cost,boot,last]
  have cell_eq : ((read).cells.map (Assembly.Cell.cost y x y)) =
      ((src).cells.map (Assembly.Cell.cost y x y)) := by
    change (List.ofFn _).map _ = (List.ofFn _).map _
    rw [List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext cell_price)
  rw [cell_eq,show (read).cells.length = Q+Q from List.length_ofFn,
    show (src).cells.length = Q+Q from List.length_ofFn]

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
