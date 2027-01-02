import WideGate
import WideMap
import PulseEmit

/-! A three-operand template for each input opcode. Instantiating
it with live operand numbers gives the exact translated gate list. -/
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

def rename (r : Fin n → Fin m) : Local (Header p) n → Local (Header p) m
  | .x i => .x (r i)
  | .cx i j => .cx (r i) (r j)
  | .ccx i j k => .ccx (r i) (r j) (r k)
  | .had i => .had (r i)
  | .t i => .t (r i)
  | .tdg i => .tdg (r i)
  | .read v i => .read v (r i)
  | .swap u v i => .swap u v (r i)

def pins : Local (Header p) (w+1) → Fin 3 → Fin (w+1)
  | .cx i j => ![i,j,0]
  | .ccx i j k => ![i,j,k]
  | .x i | .had i | .t i | .tdg i | .read _ i | .swap _ _ i => ![i,0,0]

theorem pin_values (g : Local (Header p) (w+1)) (i : Fin 3) :
    (pins g i).val = if i = 0 then wireA g else if i = 1 then wireB g else wireC g := by
  cases g <;> fin_cases i <;> rfl

def remap (g : Local (Header p) (w+1)) : Fin (span p 3+1) → Fin (span p (w+1)+1) :=
  slide (pins g) (portWidth p) (extra p)

def form (t : Token p) : List (Local (Header p) (span p 3+1)) :=
  match t.1 with
  | .flip => [.x (pin p 3 0)]
  | .cx => [.cx (pin p 3 0) (pin p 3 1)]
  | .ccx => [.ccx (pin p 3 0) (pin p 3 1) (pin p 3 2)]
  | .had => [.had (pin p 3 0)]
  | .t => [.t (pin p 3 0)]
  | .tdg => [.tdg (pin p 3 0)]
  | .read => (get (scratch p) (entry p t.2.1) (0 : Fin 3)).map Atom.lower
  | .swap => (move (scratch p) (entry p t.2.1) (entry p t.2.2) (0 : Fin 3)).map Atom.lower
  | _ => []

theorem lower (f : Fin n → Fin m) (xs : List (Atom (Header p) n)) :
    (xs.map Atom.lower).map (fun t => Op.localGate (rename f t)) =
      Physical.HeaderGate.physical (xs.map (ren f)) := by
  simp only [Physical.HeaderGate.physical,List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

theorem map_pin (g : Local (Header p) (w+1)) (i : Fin 3) :
    remap g (pin p 3 i) = pin p (w+1) (pins g i) :=
  slide_work (pins g) (portWidth p) (extra p) i

theorem exact_form (g : Local (Header p) (w+1)) :
    (form (code g)).map (fun t => Op.localGate (rename (remap g) t)) = one g := by
  cases g with
  | read v i =>
    simp only [form,Routed.PulseEmit.code]
    erw [lower,slide_get]
    rfl
  | swap u v i =>
    simp only [form,Routed.PulseEmit.code]
    erw [lower,slide_move]
    rfl
  | _ =>
    simp only [form,Routed.PulseEmit.code,literal,List.map_cons,List.map_nil,rename,map_pin]
    rfl

end Template

end
end Frodo.Security.SeedOnly.UniformGate.Wide
