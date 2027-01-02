import ReaderGuard
import ReaderGuardCount
import ReaderAlternative
import ReaderRanked

/-! The pulse device ends with the xor of the frozen answer and the
absence bit obtained from the exact physical alternative index. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit Control.Structural
open Source.Adaptive.Readout Hardware
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    {d : ℕ} {j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def absence (index : Counter (packetInput p U C true) d j) :
    Read (packetInput p U C true) d
      (fun n x r => predicate p (W n) (U n) (a.uniform.time n) (j n x r) none) :=
  ((Focus.flag a sz index).map Bool.not).congr (by
    intro n x r _
    simp only [predicate,keyOf,Option.map_none]
    cases chooseAt p (W n) (U n) (a.uniform.time n) (j n x r) <;> simp)

theorem unit_operand {I : Type} [Fintype I] [Rank I] (p : Profile)
    (f : Unit → Expr I) (s : ℕ) :
    Streaming.Formula.Batch.operand (formulaGates p) (normal p f) s 0 =
      plan p (Device.consecutive s) (f ()) := by
  let i : Fin (normal p f).count := ⟨0,by change 0 < Fintype.card Unit; simp⟩
  exact Streaming.Formula.Batch.operand_at (formulaGates p) (normal p f) s i

variable [∀ i, NeZero (U i)]

def pulseEnd (index : Counter (packetInput p U C true) d j) :
    BatchAt p U C d (fun n x r =>
      normal p (Pulse.finalGate (predicate p (W n) (U n) (a.uniform.time n) (j n x r))
        (C n) (4*a.uniform.time n))) := by
  apply Streaming.Formula.Batch.unitReader
  · intros; exact Fintype.card_unit
  · intros; rfl
  intro s src
  let pos := src.add (cellCount a sz (Counter.const 0))
  let term := Streaming.Formula.Scanned.leaf (zero:=missing p) (formulaGates p) pos
  let off := Streaming.Formula.Scanned.bit (zero:=missing p) (formulaGates p)
    (Read.const (input:=packetInput p U C true) (d:=d+2) false)
  let test := ((absence a sz index).weakenBy 2).map (fun v (x _ _ : Bool) => x ^^ v)
  refine (Streaming.Formula.Scanned.lut (formulaGates p) test term off off).congr ?_
  intro n x r _
  rw [unit_operand]
  rfl

def stepFinish (A : List ℕ → Pass) : BatchAt p U C 3 (fun n _ r =>
    last p (W n) (U n) (C n) (a.uniform.time n) (.step (A r) (atReg 1 r) (atReg 0 r))) :=
  pulseEnd a sz (Counter.reg ⟨0,by decide⟩)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
