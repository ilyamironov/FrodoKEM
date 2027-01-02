import LanePanelFinal
import CoherentGuardLane

/-! The target row of the final masked port identifies the intermediate
    row at which to evaluate the sparse read. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins MatrixOracle Simulation UniformCircuit RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w d u c : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Control.Structural
open Source.Adaptive.Readout
open private QuantumMeasuredParallel.finalHash from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large from BranchLower

def previous (h : Tape p) (x : Label p w d) :=
  BitSparse.Read.plug d x ((Panel.lastPort h w).symm (Control.visible _ _ d x).2.1,
    (Control.visible _ _ d x).2.2)

theorem previous_cost (h : Tape p) (x : Label p w d) :
    Physical.cost p w d (previous h x) = Physical.cost p w d x := by
  unfold previous Physical.cost SparseDB.recordWeight
  rw [Function.comp_apply,BitSparse.Read.plug_visible]
  rfl

theorem previous_work (h : Tape p) (x : Label p w d) :
    (Control.visible _ _ d (previous h x)).2.1.2.2.2 =
      (Control.visible _ _ d x).2.1.2.2.2 := by
  rw [previous,BitSparse.Read.plug_visible]
  rfl

theorem pull_eq (z : Packet p u c) [NeZero u] (h : Tape p) (T : Table p)
    (x : Label p w d) :
    (Coherent.lastHash (Stage.context z h T) w d).pull x = previous h x := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

theorem lane_row (z : Packet p u c) [NeZero u] (h : Tape p) (T : Table p) (j : ℕ)
    (ψ : State (Label p w d)) (x : Label p w d) :
    Coherent.output (w:=w) (Stage.context z h T) T (Wire.splitTape p h).1 (Stage.blank p) d
      (some (.lanePost,j)) ψ x = BitSparse.Read.meaning h w d ψ (previous h x) := by
  rw [Coherent.output,Wide.Common.Direct.lanePost_eq,LinearIsometryEquiv.trans_apply,
    ← pull_eq z h T x]
  exact (Coherent.lastHash (Stage.context z h T) w d).row _ x

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
