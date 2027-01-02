import ReaderExprBatch
import ReaderControl
import DirectEventBits
import StructExpr

/-! Exact comparison with the existing physical compiler. Truth tables
use its own reversible synthesis and postorder pins. The gate fields
agree even if the formula aliases inputs or uses no scratch gates. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf disj)
open Assembler (literal)
open QuantumSparseStorage.Reversible (Primitive Pin)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {I A : Type} {p : Profile} {w : ℕ}

def pin : Pin → Formula.Pin
  | .a => .a
  | .b => .b
  | .c => .c
  | .target => .target
  | .scratch => .scratch

def primitive (p : Profile) : Primitive → Formula.Step (Token p)
  | .x t => (pin t,.zero,.zero,literal .flip)
  | .cnot i t => (pin i,pin t,.zero,literal .cx)
  | .toffoli i j t => (pin i,pin j,pin t,literal .ccx)

def formulaGates (p : Profile) : Formula.Gates (Token p) :=
  ⟨literal .flip,literal .cx,fun f =>
    (QuantumSparseStorage.Reversible.compile f).map (primitive p)⟩

def plan (p : Profile) (src : I → ℕ) : Expr I → Formula.Plan (Token p)
  | .var i => Formula.leaf (formulaGates p) (src i)
  | .bit v => Formula.bit (formulaGates p) v
  | .lut f a b c => Formula.lut (formulaGates p) f (plan p src a) (plan p src b) (plan p src c)

@[simp] theorem plan_size (p : Profile) (src : I → ℕ) (e : Expr I) :
    (plan p src e).size = e.size := by
  induction e <;> simp only [plan,Formula.leaf,Formula.bit,Formula.lut,Expr.size, *]

theorem plan_disj (p : Profile) (src : I → ℕ) (f : A → Expr I) (xs : List A) :
    plan p src (disj f xs) =
      Formula.disj (formulaGates p) (xs.map (fun j => plan p src (f j))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [disj,Source.Adaptive.Readout.either,plan,List.map_cons,Formula.disj,ih]
    rfl

theorem plan_anyOf [Fintype A] [Rank A] (p : Profile) (src : I → ℕ) (f : A → Expr I) :
    plan p src (anyOf f) =
      Formula.vector (formulaGates p) (fun j => plan p src (f (Rank.enum A j))) := by
  rw [anyOf,plan_disj,Rank.ordered,List.map_ofFn]
  rfl


theorem fields_lut (B : StructExpr.Bank I (w+1)) (u v r : ℕ) (f : Formula.Table) :
    (StructExpr.lut (Header p) (StructExpr.pins B u v r (r+1)) f).map fields =
    Formula.table (formulaGates p) (fun i => (B.pos i).val) u v r B.cap f := by
  have atPin (j : Pin) :
      (StructExpr.pins B u v r (r+1) j).val =
      Formula.addr (fun i => (B.pos i).val) u v r B.cap (pin j) := by
    cases j <;> rfl
  simp only [StructExpr.lut,Formula.table,formulaGates,List.map_map]
  apply congrArg (fun g => (QuantumSparseStorage.Reversible.compile f).map g)
  funext t
  cases t <;>
    simp only [Function.comp_apply,StructExpr.gate,fields,PulseEmit.wireA,PulseEmit.wireB,
      PulseEmit.wireC,PulseEmit.code,primitive,Formula.place,Formula.addr,atPin]

theorem fields_build (B : StructExpr.Bank I (w+1)) (e : Expr I) (k : ℕ) :
    (StructExpr.build B (Header p) e k).map fields =
    (plan p (fun i => (B.src i).val) e).run (fun i => (B.pos i).val) B.cap k := by
  induction e generalizing k with
  | var => rfl
  | bit v => cases v <;> rfl
  | lut f a b c ha hb hc =>
    simp only [StructExpr.build,List.map_append,ha,hb,hc,plan,
      Formula.lut,Formula.root,plan_size,StructExpr.root]
    refine congrArg (List.append _) ?_
    exact fields_lut B _ _ _ f

theorem fields_finish (B : StructExpr.Bank I (w+1)) (e : Expr I) (h : B.cap = 3*e.size+1) :
    (StructExpr.finish B (Header p) e).map fields =
    Formula.finish (formulaGates p) reverseTag (plan p (fun i => (B.src i).val) e)
      (fun i => (B.pos i).val) B.dst.val := by
  have back (xs : List (Local (Header p) (w+1))) :
      (Structural.Control.undo xs).map fields =
      (xs.map fields).reverse.map (Indexed.replace reverseTag) := by
    simp only [Structural.Control.undo,List.map_reverse,List.map_map,
      Function.comp_def]
    apply congrArg List.reverse
    apply List.map_congr_left
    exact fun gate _ => fields_dagger gate
  rw [StructExpr.finish,List.map_append,List.map_append,back,fields_build,h]
  simp only [Formula.finish,Formula.root,plan_size,StructExpr.root,List.map_cons,List.map_nil]
  rfl

theorem fields_emit (e : Expr I) (src : I → Fin (w+1)) (dst : Fin (w+1))
    (tmp : Fin (3*e.size+2) → Fin (w+1)) (base : ℕ)
    (ordered : ∀ i, (tmp i).val = base+i.val) :
    (StructExpr.emit (Header p) e src dst tmp).map fields =
    Formula.finish (formulaGates p) reverseTag (plan p (fun i => (src i).val) e)
      (Formula.bank base dst.val e.size) dst.val := by
  have eq : (fun i => ((StructExpr.location e src dst tmp).pos i).val) =
      Formula.bank base dst.val e.size := by
    funext i
    by_cases h : i < 3*e.size+2
    · simp only [StructExpr.location,Formula.bank,dite_eq_left h,ite_eq_left h,ordered]
    · simp only [StructExpr.location,Formula.bank,dite_eq_right h,ite_eq_right h]
  rw [StructExpr.emit,fields_finish _ _ rfl,eq]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
