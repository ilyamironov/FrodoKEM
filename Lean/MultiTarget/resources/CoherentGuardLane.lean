import CoherentGuardGate
import StageInputs

/-! Split a fused lane at the measured read. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Common
open QuantumChallengeCell QuantumSparseStorage.SlotGates Physical
open WidePort.Sparse.Turn (plan)
open BitSparse.Packed (Step reserveSize meaning)
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance


namespace Direct

open Source Source.Adaptive Source.Adaptive.Readout
open Figure5MeasuredMulti Figure5MixtureSecurity Games
variable {u c : ℕ}


open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large from BranchLower

theorem act_sequence {I Y : Type} [Fintype I] [Fintype Y] (U V : Unitary I) :
    act (fun _ : Y => U.trans V) =
      (act (fun _ : Y => U)).trans (act (fun _ => V)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨y,x⟩
  rfl

theorem lift_sequence {I : Type} [Fintype I] (Y : Type) [Fintype Y] (U V : Unitary I) (d : ℕ) :
    Control.liftGate Y (U.trans V) d =
      (Control.liftGate Y U d).trans (Control.liftGate Y V d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change act (B:=Control.Space I Y d) (fun _ : Y => Control.liftGate Y (U.trans V) d) = _
    rw [ih]
    exact act_sequence _ _

theorem lanePost_eq (z : Packet p u c) [NeZero u] (h : PrivateCoins.Tape p)
    (T : Table p) (w d j : ℕ) :
    (Pulse.meaning (Stage.context z h T) T (Wire.splitTape p h).1 (Stage.blank p)
      (some (.lanePost,j))).eval (Physical.emptyEntry p w) d =
    (BitSparse.Read.meaning h w d).trans
      (Control.liftGate (Physical.Entry p w) (Branch.large (Field p)
        (Ports.work (fixedQuery (QuantumMeasuredParallel.finalHash (0 : Fin 1))
          (Stage.context z h T).tables.final))) d) := by
  let U : Unitary (Source.Wires p w × DB (Derive p) (Seed p)) :=
    Rewind.Frame.gRead (StructPort.Measured.sourcePort h w)
  let V : Unitary (Source.Wires p w × DB (Derive p) (Seed p)) :=
    Ports.work (fixedQuery (QuantumMeasuredParallel.finalHash (0 : Fin 1))
      (Stage.context z h T).tables.final)
  change Control.liftGate (Physical.Entry p w)
    (act (fun _ : Field p => U.trans V)) d =
    (Control.liftGate (Physical.Entry p w) (act (fun _ : Field p => U)) d).trans
      (Control.liftGate (Physical.Entry p w) (act (fun _ : Field p => V)) d)
  rw [act_sequence,lift_sequence]

end Direct
end Common
end
end Frodo.Security.SeedOnly.UniformGate.Wide
