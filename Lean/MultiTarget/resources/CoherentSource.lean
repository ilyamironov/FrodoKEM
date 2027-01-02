import CoherentSelected
import StructPublic
import BitSparseBlocks

/-! Source budgets and exact signed-game readout on the generated tree.
A collision bucket bounds the number of marked alternatives, whereas the
clock bound limits the number of probes and the length of each sweep. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable {p : Profile} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    (h : PrivateCoins.Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j cap z h T

theorem source_fits (base : Ietf.Primitives) :
    (R).tree.Fits (R).height (Q + Q)
      (2 * occupancy (fun _ : GHS5.Slot U cap => ()) z.1.salt) := by
  have f := Source.Adaptive.bounded a j base cap z.1.keys T (splitTape p h).1
  have g := Source.Adaptive.paired a j cap z.1.keys T (splitTape p h).1
  rw [Source.Adaptive.generated] at f g
  exact Branch.Tree.lower_fits _ (Stage.blank p)
    (Transport.fits (Stage.context z h T) g [] f le_rfl)

theorem source_within : Control.Structural.Within (R).tree (4*Q) :=
  (Source.Adaptive.timed_generated a j cap z.1.keys T (splitTape p h).1).bound
    (Stage.context z h T) (Stage.blank p) []

theorem source_evaluate (mode : Public.Mode) :
    Control.Structural.score z.1.candidate (R).tree (R).height (Q+Q) (4*Q)
      (Branch.put (Stage.blank p) (emptyInit (EuclideanSpace.single (Source.blank p W false) 1)))
      mode (Physical.emptyEntry p W) =
    Routed.evaluate ((splitTape p h).1 ∘ z.1.keys) z.1.fallback
      (MatrixOracle.reencrypt z.2 z.1.keys (splitTape p h).1 T) TwoMarks.pad
      (Source.Adaptive.program a j cap z.1.keys T (splitTape p h).1)
      ((a.strategy j T).initial z.1.keys) z.1.salt
      ((splitTape p h).2.1,(splitTape p h).2.2,z.1.pads) z.1.body z.1.candidate
      Q (4*Q) mode := by
  rw [Source.Adaptive.generated]
  rfl

theorem source_score (base : Ietf.Primitives)
    (v : GHS5.Slot U cap → Rich p) (salts : GHS5.Slot U cap → Salt p)
    (aux : Shared.Coins p U cap) (body : GHS5.Slot U cap → Body p)
    (m : GHS5.Slot U cap → Field p) (mode : Public.Mode) :
    let data : Wire.PublicData p U cap :=
      ⟨fun r => (v (r,0)).1,fun r => (v (r,0)).2.2.2,salts,aux.2.2,body,m⟩
    let pkt := (data,MatrixOracle.registered (ofBase p base) data.keys)
    let tape := (splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)
    let table := (v (0,0)).2.1
    let run := Routed.Joint.programs a j cap pkt tape table
    Control.Structural.score m run.tree run.height (Q+Q) (4*Q)
      (Branch.put (Stage.blank p) (emptyInit (EuclideanSpace.single (Source.blank p W false) 1)))
      mode (Physical.emptyEntry p W) =
      Hybrid.win (publicTest base (a.strategy j) cap Q Q Q (a.fit j) v salts aux body m mode) := by
  intro data pkt tape table run
  have eq := source_evaluate a j cap pkt tape table mode
  refine eq.trans ?_
  unfold tape pkt at *
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [MatrixOracle.reencrypt_eq]
  exact Routed.generatedScore_eq a j cap base v salts aux body m mode

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
