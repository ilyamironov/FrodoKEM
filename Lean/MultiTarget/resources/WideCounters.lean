import WideTemplate
import ReaderObsArithmetic
import StreamLoops

/-! Generate absolute wire numbers in each of the three regions.
In particular, a scratch index is relative to the current source width. -/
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

variable {g : Operand p U C W}

def number (widthGen : Streaming.Box.Unary W) (a : Gate p U C W d g) (j : Fin (span p 3+1)) :
    Counter (packetInput p U C true) d (fun i v r => (remap (g i v r) j).val) := by
  let offset : Counter (packetInput p U C true) d (fun _ _ _ => portWidth p) := Counter.const _
  induction j using Fin.addCases (m:=portWidth p+3) (n:=extra p) with
  | left j =>
    induction j using Fin.addCases (m:=portWidth p) (n:=3) with
    | left j =>
      refine (Counter.const j.val).congr ?_
      intro i v r _
      simp [remap,slide,address]
    | right j =>
      by_cases hj : j = 0
      · refine (offset.add a.first).congr ?_
        intro i v r _
        simp [remap,slide,work,pin_values,hj]
      by_cases hj' : j = 1
      · refine (offset.add a.second).congr ?_
        intro i v r _
        simp [remap,slide,work,pin_values,hj']
      · refine (offset.add a.third).congr ?_
        intro i v r _
        simp [remap,slide,work,pin_values,hj,hj']
  | right j =>
    refine ((offset.add (Counter.unary widthGen 1)).add (Counter.const (1+j.val))).congr ?_
    intro i v r _
    simp only [remap,slide,Fin.addCases_right,Fin.val_natAdd,one_mul,Nat.add_assoc]

def cell (widthGen : Streaming.Box.Unary W) (a : Gate p U C W d g) (t : Local (Header p) (span p 3+1)) :
    Gate p U C (fun i => span p (W i+1)) d
      (fun i v r => rename (remap (g i v r)) t) := by
  let zero : Counter (packetInput p U C true) d (fun _ _ _ => 0) := Counter.const 0
  cases t with
  | x i => exact ⟨number widthGen a i,zero,zero,Read.const (literal .flip)⟩
  | cx i j => exact ⟨number widthGen a i,number widthGen a j,zero,Read.const (literal .cx)⟩
  | ccx i j k =>
    exact ⟨number widthGen a i,number widthGen a j,number widthGen a k,Read.const (literal .ccx)⟩
  | had i => exact ⟨number widthGen a i,zero,zero,Read.const (literal .had)⟩
  | t i => exact ⟨number widthGen a i,zero,zero,Read.const (literal .t)⟩
  | tdg i => exact ⟨number widthGen a i,zero,zero,Read.const (literal .tdg)⟩
  | read v i => exact ⟨number widthGen a i,zero,zero,Read.const ((.read,v,(initial p 0).1) : Token p)⟩
  | swap v t i => exact ⟨number widthGen a i,zero,zero,Read.const ((.swap,v,t) : Token p)⟩

end Template

end
end Frodo.Security.SeedOnly.UniformGate.Wide
