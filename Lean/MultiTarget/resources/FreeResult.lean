import FreeMonitor
import FreePrice
import FreeWidthIndexed
import FreeScriptMeter
import FreePoly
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
local notation "mv" => WidePort.Sparse.Held.moves Q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
local notation "priv" => ticks*(4*U+10)+(8*Q+2)*(2*U+2)

theorem exact_calls : ((executable a j cap z).compile (Q+Q)).program.calls = priv := by
  erw [executable,indexed_calls,interpreter,freeBody_calls]

theorem exact_queries (h : Tape p) :
    (((executable a j cap z).compile (Q+Q)).program.lower h).queries = ticks*(16*Q+10) := by
  erw [executable,indexed_queries,interpreter,freeBody_queries]

theorem limit (v x y : ℕ) :
    ((executable a j cap z).compile (Q+Q)).program.weighted v x y ≤ scriptPrice Q ((4*U+10)*v + (16*Q+10)*x +
      (Coherent.Synth.blocks p W Q+mv+2*U+6)*y)
      ((2*U+2)*v+(WideRead.Board.operations p W U cap Q+5-(2*U+2))*y) y := by
  refine (indexed_limit a j cap z k₀ (zero p U) (interpreter a j cap z) v x y).trans ?_
  have body := freeBody_limit cx W Q k₀ ℓ le_rfl z ok le_rfl v x y
  unfold scriptPrice interpreter
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right body _)) _)) _) _

theorem space_bound : Storage.bits (Assembly.Joint (Q+Q) Z) ≤ indexedJointBits p W U cap Q k₀ ℓ :=
  indexed_joint_width p W U cap Q k₀ ℓ

def emitted (A : MatrixOracle.Oracle p) := Assembly.emit (builder a j cap A) (Q+Q)

theorem implements (base : Ietf.Primitives) :
    Shared.Implements (fullMachine (emitted a j cap (ofBase p base))) base
      (a.strategy j) Q Q Q (a.fit j) :=
  Assembly.assembled _ _ _ _ _ _ _
    (corresponds a j cap (fun _ : Unit => base) ()).parts

theorem short_eq {X : Type} [Fintype X] (μ : GHS25.Selector.Shift.Law X)
    (base : X → Ietf.Primitives) :
    shortJoint μ base (fun x => emitted a j cap (ofBase p (base x))) priv =
      publicJointCPA μ base (fun _ => a.strategy j) cap Q Q Q (fun _ => a.fit j) :=
  shortJoint_eq μ base _ _ _ _ _ _ _ (fun x data =>
    (exact_calls a j cap (data,MatrixOracle.registered (ofBase p (base x)) data.keys)).le)
    (fun x => implements a j cap (base x))
end
end Frodo.Security.SeedOnly.UniformGate.Free
