import LanePanelLast
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins MatrixOracle.Fetch Source.Translate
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
variable {p : Profile} {w : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
open private QuantumMeasuredParallel.finalHash from SecurityProofs.Quantum.MeasuredParallel

def lastPort (h : Tape p) (w : ℕ) :=
  Coherent.xorPort (QuantumMeasuredParallel.finalHash (p:=p)
    (W:=PortT p × Bits (w+1)) (0 : Fin 1)) (Wire.splitTape p h).2.2

theorem finish_on (h : Tape p) (T : Table p) (x : Source.Wires p w) :
    Pull h T (finish p) (input true (Source.view p w ((lastPort h w).symm x)).1)
      (input true (Source.view p w x).1) := by
  apply finish_ok
  have go := Coherent.Synth.final_frame w h x
  let project := fun z : Register p (Source.Translate.width p w) =>
    (z.1,((@concat (spill p) (w+1)).symm z.2).1)
  have same (y : Source.Wires p w) :
      project (reorder p w y) = divide p (Source.view p w y).1 := by
    simp only [project,reorder,Equiv.trans_apply,Source.Translate.extend,
      Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  rw [←same,lastPort,go,←same]
  change project (Coherent.Synth.conditional h true (reorder p w x)) =
    Coherent.Synth.conditional h true (project (reorder p w x))
  generalize reorder p w x = t
  unfold Coherent.Synth.conditional
  cases e : Coherent.Synth.tag true t.1.2.1 <;> simp only [project,ite_true,
    Bool.false_eq_true,ite_false,WidePort.hashOut]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
