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
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [NeZero (caps j)] (z : Packet p (users j) (caps j))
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

namespace Printed

def test (i : Fin (SynthReader.Detector.count Q)) : Program p Z :=
  letI : ∀ i, NeZero ((PublicGen.ofFamily a sz).u i) := hu
  let rows := PublicGen.Address.fetch (PublicGen.ofFamily a sz) j z ops fit i
  let addr := WideRead.bus (WideRead.Board.finalLayout W Q S z)
  let g := rows.map fun r => FreeDetect.splice addr r.1 r.2.1 r.2.2
  (((g.map (FreeDetect.widen a j cap k₀)).getD Indexed.nop).reserve (Aux p U)).reserve (Register p N)

theorem test_eq (i : Fin (SynthReader.Detector.count Q)) :
    test a sz j z i = Indexed.test a j cap z k₀ (Aux p U) i := by
  unfold test
  let : ∀ i, NeZero ((PublicGen.ofFamily a sz).u i) := hu
  erw [PublicGen.Address.fetch_exact (PublicGen.ofFamily a sz) j z ops fit i]
  rfl


def sample (f : PrivateCoins.Program p B) (i : Fin (Q+Q)) : Assembly.Cell p Z :=
  ⟨Indexed.allTicks a j cap z k₀ f (.inr (.inl i)), test a sz j z i.castSucc,
    Indexed.allTicks a j cap z k₀ f (.inr (.inr i)), Indexed.mark a j cap k₀ (Aux p U)⟩

def script (f : PrivateCoins.Program p B) : Assembly.Script p Z where
  initial := (initial p N,(assemble a j cap z k₀ (zero p U) f).initial)
  boot := Indexed.start a j cap z k₀ f
  cells := List.ofFn (sample a sz j z f)
  decide := test a sz j z (Fin.last (Q+Q))
  event := Indexed.mark a j cap k₀ (Aux p U)

theorem script_eq (f : PrivateCoins.Program p B) : script a sz j z f = indexed a j cap z k₀ (zero p U) f := by
  have e : sample a sz j z f = Indexed.sample a j cap z k₀ f := by
    funext i
    rw [sample,test_eq]
    rfl
  rw [script,e,test_eq]
  rfl

end Printed
end
end Frodo.Security.SeedOnly.UniformGate.Free
