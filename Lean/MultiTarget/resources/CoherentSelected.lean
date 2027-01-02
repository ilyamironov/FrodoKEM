import CoherentPins

/-! Use the actual selected row of a generated program. The hardware
selector produces one word of wires. A record save may change the
history, so the erasure proof uses row stability of the chosen code. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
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

open Source.Adaptive
variable {J : Type} [Fintype J] {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    (h : Tape p) (T : Table p) (A : Pass) (i : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "V" => Stage.context z h T
local notation "G" => Prod.fst (Wire.splitTape p h)
local notation "b₀" => Stage.blank p
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h T
local notation "opcode" => Pulse.run V W ops A i
local notation "Z" => Physical.emptyEntry p W

theorem row (x : Label p W d) (v : State (Label p W d)) :
    (Pulse.meaning V T G b₀ (opcode (tags d x))).eval Z d v x =
      (tick (R).tree d A i).eval Z v x := by
  rw [Pulse.generated_correct]
  exact Pulse.seek_row Z _ x v

theorem selected (hi : i < 4*Q) (e : Label p W d → J)
    (f : J → Word (Pins.Code p W U Q))
    (right : ∀ x, f (e x) = Pulse.Payload.encode (4*Q) (opcode (tags d x)))
    (body : Pulse.Output p W U → Unitary J)
    (x y : Label p W d)
    (good : ∀ o, body o (EuclideanSpace.single (e x) 1) (e y) =
      (Pulse.meaning V T G b₀ o).eval Z d (EuclideanSpace.single x 1) y) :
    dispatch f (fun v => body (Pulse.Payload.decode (4*Q) v))
      (EuclideanSpace.single (clean _ (e x)) 1) (clean _ (e y)) =
      (tick (R).tree d A i).eval Z (EuclideanSpace.single x 1) y := by
  apply coherent_entry e
  · intro v t eq
    rw [← row a j cap z h T A i y v,← row a j cap z h T A i y t]
    apply Pulse.run_restrict
    intro r same
    apply eq
    rw [right,right,same]
  · intro _
    rw [right,Pulse.Payload.tick _ _ _ _ _ _ hi.le,good]
    exact row a j cap z h T A i y _

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
