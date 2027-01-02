import PublicTableRows
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace FromTable
open SynthReader.Selector (loadProgram Phase)
open PublicGen.Series (Key)
variable (table : Key ((PublicGen.ofFamily a sz).q j) → List Bool)
local notation "X" => PublicGen.ofFamily a sz
local notation "T" => PublicGen.Series.bytes a sz j z

/-! Assemble a startup, all indexed sweeps, each probe and the terminal
test against one table. No packet printer is invoked inside the script.
The existing interpreter remains the common body. -/
def fetch (f : PrivateCoins.Program p B) (b : Phase Q) (i : Fin (4*Q)) :
    Option (PrivateCoins.Program p Z) :=
  (pair a sz j table b i).map fun gr =>
    let stage := fun g => Indexed.lift (Aux p U) (Indexed.pad (2*Q) Q le_rfl p W U cap)
      (loadProgram W (2*Q) Q k₀ ℓ le_rfl z ops fit b i g)
    .seq (.block (.fixed (stage gr.1))) (.seq (f.reserve (Register p N)) (.block (.fixed (stage gr.2))))

theorem fetch_eq (f : PrivateCoins.Program p B) (b : Phase Q) (i : Fin (4*Q)) :
    fetch a sz j z T f b i = Generated.fetch a sz j z f b i := by
  unfold FromTable.fetch
  rw [pair_eq]
  rfl

def choose (f : PrivateCoins.Program p B) (b : Phase Q) (i : ℕ) : PrivateCoins.Program p Z :=
  if hi : i < 4*Q then (fetch a sz j z table f b ⟨i,hi⟩).getD Indexed.nop else Indexed.nop

def ticksFor (f : PrivateCoins.Program p B) (b : Phase Q) :=
  cascade (choose a sz j z table f b) (4*Q)

theorem ticks_eq (f : PrivateCoins.Program p B) (b : Phase Q) :
    ticksFor a sz j z T f b = Generated.ticksFor a sz j z f b := by
  have e : choose a sz j z T f b = Generated.choose a sz j z f b := by
    funext i
    simp only [choose,Generated.choose,fetch_eq]
  unfold FromTable.ticksFor
  rw [e]
  rfl

def init : Option (Shared.Circuit p P) :=
  let v : Option (Unitary (Coherent.Space p W Q k₀ ℓ)) := (startup a sz j table).map
    (fun r => QuantumChallengeCell.act fun _ =>
      Assembly.gate (fun _ => Stage.blank p) (Coherent.Synth.dummy p) r.1)
  v.map fun g => .fixed (Coherent.Synth.hold p W U Q k₀ ℓ g)

theorem init_eq : init a sz j T =
    PublicGen.Startup.init p W U Q k₀ ℓ j (MatrixOracle.serial true z) := by
  unfold FromTable.init
  rw [startup_eq]
  rfl

def start (f : PrivateCoins.Program p B) : PrivateCoins.Program p Z :=
  let g := (init a sz j table).getD (.fixed (LinearIsometryEquiv.refl ℂ _))
  .seq ((publicPart (Aux p U) g).reserve (Register p N)) (ticksFor a sz j z table f (.inl 0))

theorem start_eq (f : PrivateCoins.Program p B) :
    start a sz j z T f = Generated.start a sz j z f := by
  unfold FromTable.start
  rw [init_eq,ticks_eq]
  rfl

def test (i : Fin (SynthReader.Detector.count Q)) : PrivateCoins.Program p Z :=
  let parsed := rows a sz j table i
  let addr := WideRead.bus (WideRead.Board.finalLayout W Q S z)
  let g := parsed.map fun r => FreeDetect.splice addr r.1 r.2.1 r.2.2
  (((g.map (FreeDetect.widen a j cap k₀)).getD Indexed.nop).reserve (Aux p U)).reserve (Register p N)

theorem test_eq (i : Fin (SynthReader.Detector.count Q)) :
    test a sz j z T i = Generated.test a sz j z i := by
  unfold FromTable.test
  rw [rows_eq]
  rfl

def sample (f : PrivateCoins.Program p B) (i : Fin (Q+Q)) : Assembly.Cell p Z :=
  ⟨ticksFor a sz j z table f (.inr (.inl i)), test a sz j z table i.castSucc,
    ticksFor a sz j z table f (.inr (.inr i)), Indexed.mark a j cap k₀ (Aux p U)⟩

def script (f : PrivateCoins.Program p B) : Assembly.Script p Z where
  initial := (initial p N,(assemble a j cap z k₀ (zero p U) f).initial)
  boot := start a sz j z table f
  cells := List.ofFn (sample a sz j z table f)
  decide := test a sz j z table (Fin.last (Q+Q))
  event := Indexed.mark a j cap k₀ (Aux p U)

theorem script_eq (f : PrivateCoins.Program p B) :
    script a sz j z T f = Generated.script a sz j z f := by
  have e : sample a sz j z T f = Generated.sample a sz j z f := by
    funext i
    unfold FromTable.sample
    rw [test_eq,ticks_eq,ticks_eq]
    rfl
  unfold FromTable.script
  rw [e,test_eq,start_eq]
  rfl

def run := script a sz j z table (interpreter a j cap z)

theorem run_eq : run a sz j z T = Generated.run a sz j z :=
  script_eq a sz j z (interpreter a j cap z)

end FromTable
end
end Frodo.Security.SeedOnly.UniformGate.Free
