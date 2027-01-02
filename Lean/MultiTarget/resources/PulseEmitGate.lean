import StreamOpcode

/-! Serialize a local instruction from live unary operands and a finite
opcode with two header literals. Unused wire addresses are zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.PulseEmit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Assembler (ins literal instruction)
open MatrixOracle (Packet serial)
open Streaming (atReg Counter Read Script packetInput)
variable {p : Profile} {U C W : ℕ → ℕ} {d w : ℕ}


def wireA : Local (Header p) (w+1) → ℕ
  | .x i | .cx i _ | .ccx i _ _ | .had i | .t i | .tdg i | .read _ i | .swap _ _ i => i.val

def wireB : Local (Header p) (w+1) → ℕ
  | .cx _ j | .ccx _ j _ => j.val
  | _ => 0

def wireC : Local (Header p) (w+1) → ℕ
  | .ccx _ _ k => k.val
  | _ => 0

def code : Local (Header p) (w+1) → Token p
  | .x _ => literal .flip
  | .cx _ _ => literal .cx
  | .ccx _ _ _ => literal .ccx
  | .had _ => literal .had
  | .t _ => literal .t
  | .tdg _ => literal .tdg
  | .read v _ => (.read,v,(initial p 0).1)
  | .swap v t _ => (.swap,v,t)

def offsets (p : Profile) (i j k : ℕ) : List (Token p) :=
  literal .reset :: (List.replicate i (literal .incA) ++
    List.replicate j (literal .incB) ++ List.replicate k (literal .incC))

theorem local_instruction (g : Local (Header p) (w+1)) :
    offsets p (wireA g) (wireB g) (wireC g) ++ [code g,literal .reset] =
      instruction (Op.localGate g) := by
  cases g <;> rfl

variable {v : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def repeatToken (a : Counter (packetInput p U C true) d v) (t : Token p) :
    ScriptAt p U C d (fun n z r => List.replicate (v n z r) t) :=
  (Streaming.Script.cursor a [t]).congr (fun n z r _ => by
    unfold UniformCircuit.Routine.Gen.copies
    induction v n z r with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.flatten_cons,ih]; rfl)

def printOffsets {b c : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (x : Counter (packetInput p U C true) d v)
    (y : Counter (packetInput p U C true) d b)
    (z : Counter (packetInput p U C true) d c) :
    ScriptAt p U C d (fun n u r => offsets p (v n u r) (b n u r) (c n u r)) :=
  (Streaming.Script.fixed [literal .reset]).append
    (((repeatToken x (literal .incA)).append (repeatToken y (literal .incB))).append
      (repeatToken z (literal .incC)))

def printToken {f : ∀ n, Packet p (U n) (C n) → List ℕ → Token p}
    (a : Read (packetInput p U C true) d f) :
    ScriptAt p U C d (fun n z r => [f n z r,literal .reset]) :=
  a.branch (body:=fun t _ _ _ => [t,literal .reset]) (fun _ => Streaming.Script.fixed _)

abbrev Operand (p : Profile) (U C W : ℕ → ℕ) :=
  ∀ n, Packet p (U n) (C n) → List ℕ → Local (Header p) (W n+1)

structure Gate (p : Profile) (U C W : ℕ → ℕ) (d : ℕ) (g : Operand p U C W) where
  first : Counter (packetInput p U C true) d (fun n z r => wireA (g n z r))
  second : Counter (packetInput p U C true) d (fun n z r => wireB (g n z r))
  third : Counter (packetInput p U C true) d (fun n z r => wireC (g n z r))
  opcode : Read (packetInput p U C true) d (fun n z r => code (g n z r))

def Gate.print {g : Operand p U C W} (a : Gate p U C W d g) :
    ScriptAt p U C d (fun n z r => instruction (Op.localGate (g n z r))) :=
  ((printOffsets a.first a.second a.third).append (printToken a.opcode)).congr
    fun n z r _ => local_instruction (g n z r)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.PulseEmit
