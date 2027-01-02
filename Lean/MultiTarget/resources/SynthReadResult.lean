import SynthReadScript
import SynthBudget
import SynthTransport
import SynthReaderTight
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
local notation "read" => parsed cx ok a j cap z coin k hk
local notation "out" => monitorAt cx ok a j cap z coin k hk

theorem related (h : Tape p) : SynthTransport.Rel h T ι src read := by
  refine ⟨rfl,(begin_ok cx ok a j cap z coin k hk).link T,?_,
    (end_ok a j cap z coin k).link T,ready_ok a j cap z k⟩
  exact SynthTransport.cells_ofFn (cells cx ok a j cap z coin k hk)
    (gateCell cx ok a j cap z coin k hk) (fun i =>
     ⟨(run cx ok a j cap z coin k hk (.inr (.inl i))).link T,
      (check_ok a j cap z coin k i).link T,
      (run cx ok a j cap z coin k hk (.inr (.inr i))).link T, ready_ok a j cap z k⟩)

theorem output_eq (mode : Public.Mode) :
    (out).output T mode = (machine cx ok a j cap z coin k hk).output T mode :=
  (related cx ok a j cap z coin T k hk (fun _ => Stage.blank p)).output
    (fun _ _ h => congrArg Prod.snd h) (Q+Q) mode

theorem amplified_charge (r x y : ℕ) :
    ((out).execute r).charge x y = ((machine cx ok a j cap z coin k hk).execute r).charge x y := by
  rw [Shared.Monitor.execute,Shared.Monitor.execute,Shared.Circuit.amplify_cost,
    Shared.Circuit.amplify_cost,charge]

def space (p : Profile) (w u c q k t : ℕ) :=
  portWidth p + Packed.Tick.Sweep.wires p w u c q (2*q) + allocation p w u c q k t

theorem storage : Storage.bits (Assembly.Joint (Q+Q) A) ≤ space p W U cap Q k t := by
  have eq : Storage.bits (Assembly.Joint (Q+Q) A) =
      Storage.bits (S₀ × Assembly.Joint (Q+Q) P) := by
    unfold Storage.bits Assembly.Joint Flag.Joint
    simp only [Fintype.card_prod]
    rw [Nat.mul_left_comm]
  have hn : N ≤ Packed.Tick.Sweep.wires p W U cap Q (2*Q) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (stage).fits) _
  rw [eq]
  exact product ((UniformGate.width p N).trans (Nat.add_le_add_left hn _)) (width ..)

/-- Reader input and scratch are counted along with the parser and printed
program. Detector inputs can differ at every use, including inverse calls. -/
def readerCosts (r : ℕ) : Prop :=
  SynthReader.Bill.live W n₀ k z ops fit t ≤ SynthReader.Bill.space p W U cap Q n₀ k t ∧
    ∀ (x : Fin (2*r+1) → Fin (SynthReader.Detector.count Q) → Fin 4 → Fin (PackedDetector.A p) → Bool)
      (y : Fin (2*r+1) → Fin (SynthReader.Detector.count Q) → Fin 4 → Fin (PackedDetector.F p) → Bool),
    SynthReader.Bill.amplified W n₀ k z ops fit coin r x y ≤
      SynthReader.Bill.tightTime p W U cap Q n₀ k t r

theorem readerCosts_ok (r : ℕ) : readerCosts a j cap z coin k r :=
  ⟨SynthReader.Bill.live_le W n₀ k z ops fit t,
    SynthReader.Bill.amplified_tight W n₀ k z ops fit coin r⟩

theorem verified (base : Ietf.Primitives) (data : Wire.PublicData p U cap)
    (mode : Public.Mode) (r x y : ℕ) :
    let pkt := (data,MatrixOracle.registered (ofBase p base) data.keys)
    let m := monitorAt cx ok a j cap pkt coin k hk
    m.output T mode = publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode ∧
    (m.execute r).queries = (2*r+1)*total Q ∧
    (m.execute r).charge x y ≤ tariff p W Q r x y ∧
    Storage.bits (Assembly.Joint (Q+Q)
      (Register p (Packed.Tick.Sweep.wires p W U cap Q (Routed.Joint.programs a j cap pkt
        (fun _ => Stage.blank p) (dummy p)).height) × P)) ≤ space p W U cap Q k t ∧
    readerCosts a j cap pkt coin k r := by
  intro pkt m
  obtain ⟨calls,cost,_⟩ := resources cx ok a j cap pkt coin k hk r x y
  exact ⟨(output_eq cx ok a j cap pkt coin T k hk mode).trans
    (public_output cx ok a j cap coin T k hk base data mode),
    (amplified_charge cx ok a j cap pkt coin k hk r 1 0).trans calls,
    (amplified_charge cx ok a j cap pkt coin k hk r x y).trans_le cost,
    storage a j cap pkt k (t:=t),readerCosts_ok a j cap pkt coin k r⟩

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
