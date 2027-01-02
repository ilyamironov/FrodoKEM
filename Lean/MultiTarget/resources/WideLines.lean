import WideCounters

/-! Replace an indexed instruction by the instruction stream for
its instantiated template. The loop is over the input count. -/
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

namespace Template
open Routed.PulseEmit UniformCircuit.Routine
open Assembler (ins literal instruction)
open Streaming (atReg Counter Read Script packetInput)
open Routed (ScriptAt)
variable {U C W : ℕ → ℕ} {m : ℕ}

def writeList {g : Operand p U C W} (u : Streaming.Box.Unary W)
    (a : Gate p U C W d g) (xs : List (Local (Header p) (span p 3+1))) :
    ScriptAt p U C d (fun i v r =>
      ins (xs.map fun t => Op.localGate (rename (remap (g i v r)) t))) := by
  induction xs with
  | nil => exact Streaming.Script.fixed []
  | cons x xs ih => exact (cell u a x).print.append ih

def write {g : Operand p U C W} (u : Streaming.Box.Unary W)
    (a : Gate p U C W d g) :
    ScriptAt p U C d (fun i v r => ins (one (g i v r))) :=
  (a.opcode.branch (body:=fun t i v r =>
      ins ((form t).map fun x => Op.localGate (rename (remap (g i v r)) x)))
    (fun t => writeList u a (form t))).congr
      (fun i v r _ => congrArg ins (exact_form (g i v r)))

theorem loop (xs : List (Local (Header p) (w+1)))
    (f : List ℕ → List (Token p)) (ctx : List ℕ) (i : ℕ)
    (eq : ∀ j (hj : j < xs.length),
      f ((xs.length-j-1)::(i+j)::ctx) = ins (one xs[j])) :
    Streaming.Script.iterations f ctx i xs.length = ins (emit (xs.map Op.localGate)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have head := eq 0 (by simp)
    simp only [List.length_cons,Nat.sub_zero,Nat.add_zero,Nat.add_sub_cancel,
      List.getElem_cons_zero] at head
    have tail (j : ℕ) (hj : j < xs.length) :
        f ((xs.length-j-1)::(i+1+j)::ctx) = ins (one xs[j]) := by
      have e := eq (j+1) (Nat.succ_lt_succ hj)
      rw [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right,
        show i+(j+1) = i+1+j by omega] at e
      exact e
    rw [List.length_cons,Streaming.Script.iterations,head,ih _ tail]
    simp only [emit,List.map_cons,List.flatMap_cons,localPart,ins,List.flatMap_append]

def printLines {g : Routed.PulseEmit.Program p U C W} (u : Streaming.Box.Unary W)
    (a : Lines p U C W d g) :
    ScriptAt p U C d (fun n z ctx => ins (emit ((g n z ctx).map Op.localGate))) :=
  (Streaming.Script.forCounter a.count (write u a.cell)).congr fun n z ctx _ =>
    loop _ _ _ _ (fun j hj => by
      simp only [Nat.zero_add]
      change ins (one (((g n z ctx)[j]?).getD (.x 0))) = _
      rw [List.getElem?_eq_getElem hj]
      rfl)

end Template

end
end Frodo.Security.SeedOnly.UniformGate.Wide
