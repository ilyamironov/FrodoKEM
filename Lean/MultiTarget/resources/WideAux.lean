import WideFamily
import WidePrintLaunch

/-! Serialize the translated case lists in their original ordinal order.
Both start and the signal moves use the new physical offsets. -/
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
set_option maxHeartbeats 145000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch Pad rawWidth widthLast lastWire)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

open MatrixOracle.Detect
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (ins literal)
open Routed (ScriptAt)

theorem start_tokens (p : Profile) (w : ℕ) :
    ins (start (launch p w)) =
      ins (Shadow.Print.constantBoot p) ++ ins (Placement.lift (pin p _) (launch p 0)) := by
  rw [start,ins,List.flatMap_append]
  exact congrArg₂ List.append (prefix_words p _) (launch_words p w)

def initialScript : ScriptAt p U C 0 (fun i z _ => ins ((blocks a sz i z).start)) :=
  (Streaming.Script.fixed
    (ins (Shadow.Print.constantBoot p) ++ ins (Placement.lift (pin p _) (launch p 0)))).congr
    fun i _ _ _ => (start_tokens p
      (innerWidth p (W i) (a.uniform.time i) ((full p).room a sz i))).symm

def signal {d : ℕ} (probe : List ℕ → Option ℕ) :
    ScriptAt p U C d (fun i z r =>
      Assembler.move (p:=p) ((blocks a sz i z).out (probe r)) 0 0) := by
  let addr := signalGen a sz (full p).bits
  let fixed : Counter (packetInput p U C true) d (fun _ _ _ => portWidth p) := Counter.const _
  let add : ScriptAt p U C d (fun n _ _ =>
      Routine.Gen.copies (portWidth p+1*rawWidth p (W n) (a.uniform.time n) ((full p).room a sz n))
      [literal .incA]) :=
    Streaming.Script.cursor (fixed.add (Counter.unary addr 1)) [literal .incA]
  refine ((Streaming.Script.fixed [literal .reset]).append add).congr ?_
  intro i v ctx _
  simp only [Assembler.move,copies_single,one_mul,Fin.val_zero,List.replicate_zero,List.append_nil]
  rfl

def sizeGen : Streaming.Box.Unary (width a sz) := by
  apply UnaryPlan.uniform
  change UnaryPlan (fun n => (portWidth p + (Stage.width a n (memory a sz (full p).bits n) + 1)) + (portWidth p+2))
  simp only [Stage.width,lastWire,widthLast,memory_eq,Focus.exact_width]
  let v := (UnaryPlan.const (MatrixOracle.slots p)).add (Focus.spanPlan a sz (full p).bits)
  let old := ((v.add (UnaryPlan.const 1)).add (UnaryPlan.const 1)).add
    ((v.add (UnaryPlan.const 1)).add (UnaryPlan.const 2))
  exact ((UnaryPlan.const (portWidth p)).add (old.add (UnaryPlan.const 1))).add (UnaryPlan.const _)


end
end Frodo.Security.SeedOnly.UniformGate.Wide
