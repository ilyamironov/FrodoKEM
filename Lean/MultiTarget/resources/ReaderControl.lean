import ReaderFlatten
import ReaderLines
import PulseSwitch
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus

open Assembler (literal)

/-! This is the existing physical controlled circuit, viewed through
its four serialized fields. All wire numbers, the input length and
the gate index can be unbounded. The template is fixed per opcode. -/

def reverseTag (t : Token p) : Token p :=
  match t.1 with
  | .t => literal .tdg
  | .tdg => literal .t
  | _ => t

def turnOn (p : Profile) : List (Stencil (Token p)) :=
  [(.first,.zero,.zero,literal .tdg),(.first,.zero,.zero,literal .tdg),
   (.first,.zero,.zero,literal .had),(.first,.zero,.zero,literal .t),
   (.first,.zero,.zero,literal .had),(.first,.zero,.zero,literal .t),
   (.first,.zero,.zero,literal .t)]

def markFirst (p : Profile) : Stencil (Token p) := (.enable,.first,.temp,literal .ccx)

def rule (p : Profile) (x : Token p × Bool) : List (Stencil (Token p)) :=
  match x.1.1 with
  | .flip => [(.enable,.first,.zero,literal .cx)]
  | .cx => [(.enable,.first,.second,literal .ccx)]
  | .ccx => if x.2 then
      [markFirst p,(.temp,.second,.third,literal .ccx),markFirst p] else []
  | .had => turnOn p ++ [(.enable,.first,.zero,literal .cx)] ++
      (turnOn p).reverse.map fun j => (j.1,j.2.1,j.2.2.1,reverseTag j.2.2.2)
  | .t | .tdg | .swap => [markFirst p,(.temp,.zero,.zero,x.1),markFirst p]
  | .read => [(.temp,.zero,.zero,x.1),(.enable,.temp,.first,literal .ccx),
      (.temp,.zero,.zero,x.1)]
  | _ => []

theorem fields_dagger (g : Local (Header p) (w+1)) :
    fields g.dagger = Indexed.replace reverseTag (fields g) := by
  cases g <;> rfl

theorem fields_control (g : Local (Header p) (w+1)) :
    ((Structural.Control.compile g).map (Placement.wire (place (w+1)))).map
      (fields (w:=(w+1)+1+((w+1)+2))) =
    Streaming.expand (rule p) (w+1) (fields g) := by
  cases g with
  | ccx a b i =>
    have eq : distinct (fields (Local.ccx (H:=Header p) a b i)) =
        decide (a ≠ i ∧ b ≠ i ∧ a ≠ b) := by
      apply Bool.eq_iff_iff.mpr
      simp only [distinct,fields,PulseEmit.wireA,PulseEmit.wireB,
        PulseEmit.wireC,ne_eq,Fin.ext_iff,decide_eq_true_eq]
      exact decide_eq_true_iff
    unfold Streaming.expand
    rw [eq,Structural.Control.compile]
    split
    · next h =>
      rw [decide_eq_true h]
      rfl
    · next h =>
      rw [decide_eq_false h]
      rfl
  | _ => rfl

theorem fields_controlled (gs : List (Local (Header p) (w+1))) :
    (controlled gs).map (fields (w:=(w+1)+1+((w+1)+2))) =
      (gs.map fields).flatMap (Streaming.expand (rule p) (w+1)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold controlled Structural.Control.compileAll at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.map_append,fields_control,ih,List.map_cons,
      List.flatMap_cons]

def missing (p : Profile) : Token p := literal .flip

variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    {f : ℕ → ℕ}
    {tests : ∀ n, X n → List ℕ → Pad p (f n+1)}
    {body : ∀ n, X n → List ℕ → List (Local (Header p) (f n+1))}

def replay (width : Counter input d (fun n _ _ => f n+1))
    (a : Indexed input d (missing p)
      (fun n x r => (tests n x r).map (fields (w:=(f n+1)+1+((f n+1)+2)))))
    (b : Indexed input d (missing p) (fun n x r => (body n x r).map fields)) :
    Indexed input d (missing p) (fun n x r =>
      (guarded (tests n x r) (body n x r)).map (fields (w:=(f n+1)+1+((f n+1)+2)))) :=
  ((a.append (b.compile width (rule p))).append (a.reverse.retag reverseTag rfl)).congr (by
    intro n x r _
    rw [guarded,List.map_append,List.map_append,fields_controlled,undo,List.map_map,
      List.map_reverse,List.map_map]
    simp only [Function.comp_def,List.map_reverse]
    refine congrArg (List.append _) ?_
    apply congrArg List.reverse
    apply List.map_congr_left
    intro gate _
    exact (fields_dagger gate).symm)

variable {U W C : ℕ → ℕ}
def toLines (g : PulseEmit.Program p U C W)
    (a : Indexed (packetInput p U C true) d (missing p)
      (fun n x r => (g n x r).map fields)) :
    PulseEmit.Lines p U C W d g := by
  have eq (n) (x : Packet p (U n) (C n)) (r : List ℕ) (h : r.length = d+2) :
      a.atPos n x r.tail = fields (PulseEmit.atLine g n x r) := by
    rcases r with _|⟨i,_|⟨j,r⟩⟩
    · simp at h
    · simp at h
    simp only [Indexed.atPos,List.tail_cons,List.getElem?_map,atReg,List.getElem?_cons_zero,
      Option.getD_some,PulseEmit.atLine,List.drop_succ_cons,List.drop_zero,List.getElem?_cons_succ]
    cases (g n x r)[j]? <;> rfl
  exact ⟨a.count.congr (by intros;rw [List.length_map]),
    ⟨(a.number .a).weaken.congr (fun n x r h => congrArg Prod.fst (eq n x r h)),
     (a.number .b).weaken.congr (fun n x r h => congrArg (fun t => t.2.1) (eq n x r h)),
     (a.number .c).weaken.congr (fun n x r h => congrArg (fun t => t.2.2.1) (eq n x r h)),
     a.tagAt.weaken.congr (fun n x r h => congrArg (fun t => t.2.2.2) (eq n x r h))⟩⟩

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
