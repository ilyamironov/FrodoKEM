import MonitorKernel
import MonitorEnd

/-! Cancel the invertible routing to recover the instruction contract.
An implementation of the interpreter is sufficient for every result using
the live-state body contract, including seeded trials. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural Physical

private theorem phase_code {n : ℕ} {A : Pass} (ready : Routed.Ready n A) :
    ∃ mode pos : ℕ, PublicGen.Selector.phaseAt [0,pos,mode] = A := by
  rcases ready with rfl | ⟨i, rfl | rfl⟩
  · exact ⟨0,0,rfl⟩
  · exact ⟨1,i.val,rfl⟩
  · exact ⟨2,i.val,rfl⟩

variable {p : Profile}
open QuantumSparseStorage.SlotGates
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (b : Engine a sz) (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "d" => placeWidth a sz j
local notation "L" => image a sz b j z

theorem body_of_columns {f : AddressWire.Mode p d} (ev : Executes h T f)
    (same : ∀ regs inv, gate h T (f (Select.routed a sz j z regs inv)) =
        gate h T (AddressWire.run (Select.routed a sz j z regs inv)))
    (cols : TickColumns a sz b j z h T f) : Body a sz b j z h T f := by
  intro A ha i hi y hy
  obtain ⟨mode,pos,e⟩ := phase_code ha
  let args := [i,pos,mode]
  have pick : PublicGen.Selector.phaseAt args = A := e
  have atIndex : Routine.Streaming.atReg 0 args = i := rfl
  have step := (pair a sz j z h T args y).1.column
  have rev := undo a sz j z h T args
  rw [pick,atIndex] at step rev
  have programs : (L).step mode pos i =
      Select.routed a sz j z args false ++ b.code j z ++ Select.routed a sz j z args true := rfl
  have act := cols mode pos A e ha i hi y hy
  with_reducible_and_instances rw [programs,ev.append,ev.append,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,same args false,same args true,packed_single] at act
  unfold prepared at step
  with_reducible_and_instances rw [step,← rev] at act
  exact (gate h T (AddressWire.run (Select.routed a sz j z args true))).injective act

theorem body_iff_columns {f : AddressWire.Mode p d} (ev : Executes h T f)
    (same : ∀ regs inv, gate h T (f (Select.routed a sz j z regs inv)) =
        gate h T (AddressWire.run (Select.routed a sz j z regs inv))) :
    Body a sz b j z h T f ↔ TickColumns a sz b j z h T f :=
  ⟨columns_of_body a sz b j z h T ev same, body_of_columns a sz b j z h T ev same⟩

theorem Kernel.executesBody (k : Kernel a sz) : ExecutesBody a sz (k.engine a sz) where
  ideal i pkt tape table :=
    body_of_columns a sz (k.engine a sz) i pkt tape table (logical tape table _)
      (fun _ _ => rfl) (k.correct a sz i pkt tape table)
  seeded i pkt _ coin table :=
    body_of_columns a sz (k.engine a sz) i pkt _ table (physical coin table _)
      (fun regs inv => Select.seeded a sz i pkt regs table coin inv)
      (k.seeded a sz i pkt table coin)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
