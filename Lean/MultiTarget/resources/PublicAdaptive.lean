import PublicOpcodeRead
import PublicGen
import FreeScriptIndexed
import FreeBody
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
set_option maxHeartbeats 950000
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

namespace Generated
open SynthReader.Selector (loadProgram Phase)

def fetch (f : PrivateCoins.Program p B) (b : Phase Q) (i : Fin (4*Q)) :
    Option (PrivateCoins.Program p Z) :=
  (PublicGen.Selector.pair a sz j (MatrixOracle.serial true z) (b,i)).map fun gr =>
    let stage := fun g => Indexed.lift (Aux p U) (Indexed.pad (2*Q) Q le_rfl p W U cap)
      (loadProgram W (2*Q) Q k₀ ℓ le_rfl z ops fit b i g)
    .seq (.block (.fixed (stage gr.1))) (.seq (f.reserve (Register p N)) (.block (.fixed (stage gr.2))))

theorem fetch_eq (f : PrivateCoins.Program p B) (b : Phase Q) (i : Fin (4*Q)) :
    fetch a sz j z f b i = Indexed.fetch W (2*Q) Q k₀ ℓ le_rfl z ops fit b i f := by
  rw [fetch,PublicGen.Selector.pair_eq]
  rfl

def choose (f : PrivateCoins.Program p B) (b : Phase Q) (i : ℕ) : PrivateCoins.Program p Z :=
  if hi : i < 4*Q then (fetch a sz j z f b ⟨i,hi⟩).getD Indexed.nop else Indexed.nop

def ticksFor (f : PrivateCoins.Program p B) (b : Phase Q) :=
  cascade (choose a sz j z f b) (4*Q)

theorem ticks_eq (f : PrivateCoins.Program p B) (b : Phase Q) :
    ticksFor a sz j z f b = Indexed.allTicks a j cap z k₀ f b := by
  have e : choose a sz j z f b = Indexed.choose a j cap z k₀ f b := by
    funext i
    simp only [choose,Indexed.choose,fetch_eq]
  rw [ticksFor,e]
  rfl
end Generated
end
end Frodo.Security.SeedOnly.UniformGate.Free
