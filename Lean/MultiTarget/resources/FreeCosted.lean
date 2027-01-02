import FreeResult
import FreePrimitiveRun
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

open Figure5LimitedEncoding (bits)
open SHAKEMatrix
open Primitive (depth rate)
local notation "M" => Assembly.Script.compile (executable a j cap z) (Q+Q)

theorem charged (r x y : ℕ) (h : Tape p) (i : ℕ) (hi : i ≤ r) :
    Primitive.setup p U Q r + ((((M).atTape h).execute i).charge x y +
      depth U Q i * Primitive.rate p U Q r - depth U Q i * y) ≤
        Primitive.charge p W U cap Q r x y :=
  Primitive.window_bound W U cap Q r x y M h (exact_calls a j cap z)
    (limit a j cap z _ x y) i hi

theorem live (r : ℕ) :
    Storage.bits ((MatrixOracle.Port.Addr p × (Fin U → MatrixOracle.Matrix p) ×
      Coins p (depth U Q r)) × Assembly.Joint (Q+Q) Z) +
      ((bits p)^3+1) + Horner.scratch p (2*depth U Q r) ≤
        Primitive.space p W U cap Q r :=
  Primitive.space_le p W U cap Q r (space_bound a j cap)

theorem sampled (r : ℕ) (T : Table p) (i : ℕ) (hi : i ≤ r) :
    mean (flat (Bits (PrivateCoins.seedBits (depth U Q r) (bits p)))) (fun b =>
      Hybrid.win (((M).atTape (PrivateCoins.eval (Primitive.seed p U Q r b))).trial T i)) =
    mean (flat (Tape p)) (fun h => Hybrid.win (((M).atTape h).trial T i)) :=
  Primitive.sampled_trial U Q r M T (exact_calls a j cap z).le i hi
end
end Frodo.Security.SeedOnly.UniformGate.Free
