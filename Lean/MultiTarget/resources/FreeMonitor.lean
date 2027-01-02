import FreeBody
import FreeScriptLink
import TapeWitnessRefines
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
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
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

def interpreter : Program p B :=
  freeBody cx W Q k₀ ℓ le_rfl z ok le_rfl

def executable : Assembly.Script p Z :=
  indexed a j cap z k₀ (zero p U) (interpreter a j cap z)

def builder (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) : Assembly.Script p Z :=
  executable a j cap (data,MatrixOracle.registered A data.keys)

theorem script_ok {t : ℕ} (coin : Coins p t) (h : Tape p) (T : Table p)
    (he : PrivateCoins.eval coin = h) (ha : WidePort.answer coin = WidePort.specification h) :
    SynthTransport.Rel h T (fun x => (initial p N,zero p U,clear p,x))
      (Coherent.Synth.paddedScript cx ok a j cap z coin k₀ le_rfl) (executable a j cap z) :=
  indexed_script_ok cx ok a j cap z coin k₀ le_rfl (zero p U) (interpreter a j cap z)
    h T he ha (freeBody_ok cx W Q k₀ ℓ le_rfl z ok le_rfl coin h T he ha)

theorem corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (builder a j cap) := by
  intro x
  refine Coherent.Synth.Read.refines_of_tape cx ok a j cap k₀ le_rfl (base x) _ ?_
  intro data h T t coin he ha
  refine ⟨fun r : P => (initial p N,zero p U,clear p,r),?_,?_⟩
  · exact fun _ _ e => congrArg (fun i : Z => i.2.2.2) e
  · exact script_ok a j cap (data,MatrixOracle.registered (ofBase p (base x)) data.keys)
      coin h T he ha

end
end Frodo.Security.SeedOnly.UniformGate.Free
