import ReaderExprLayer

/-! Indexed access for individual expressions and complete hardware
layers. Input dimensions and the formula at a given row can depend on
the packet and the enclosing register values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf)
open Source.Adaptive.Readout.Hardware
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8000
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}

def fixedFormula (p : Profile) {A : Type} {src : ∀ n, X n → List ℕ → A → ℕ}
    (wire : ∀ i, Counter input d (fun n x r => src n x r i)) (e : Expr A) :
    Formula.Scanned input d (missing p) (fun n x r => plan p (src n x r) e) := by
  induction e with
  | var i => exact Formula.Scanned.leaf (formulaGates p) (wire i)
  | bit v => exact Formula.Scanned.bit (formulaGates p) (Read.const v)
  | lut f a b c ha hb hc =>
    exact Formula.Scanned.lut (formulaGates p) (Read.const f) ha hb hc

variable {I O : ∀ n, X n → List ℕ → Type}
    [∀ n x r, Fintype (O n x r)] [∀ n x r, Rank (O n x r)]
    {w : ℕ → ℕ}

def orReader {src : ∀ n x r, I n x r → ℕ} {f : ∀ n x r, O n x r → Expr (I n x r)}
    (count : Counter input d (fun n x r => Fintype.card (O n x r)))
    {e : ∀ n, X n → List ℕ → Formula.Plan (Token p)}
    (body : Formula.Scanned input (d+2) (missing p) e)
    (correct : ∀ n x r, r.length = d → ∀ i : Fin (Fintype.card (O n x r)),
      Formula.rows (Fintype.card (O n x r)) (e n x) r i =
        plan p (src n x r) (f n x r (Rank.enum _ i))) :
    Formula.Scanned input d (missing p) (fun n x r => plan p (src n x r) (anyOf (f n x r))) :=
  (Formula.Scanned.vector (formulaGates p) count body).congr (by
    intro n x r hr
    rw [plan_anyOf]
    exact congrArg (Formula.vector (formulaGates p)) (funext (correct n x r hr)))

section Expression
variable {src : ∀ n x r, I n x r → Fin (w n+1)}
    {e : ∀ n x r, Expr (I n x r)}
    (read : Formula.Scanned input d (missing p) (fun n x r =>
      plan p (fun i => (src n x r i).val) (e n x r)))

def indexedSize : Counter input d (fun n x r => (e n x r).size) :=
  read.size.congr (fun _ _ _ _ => plan_size ..)

def indexedEmit {dst : ∀ n, X n → List ℕ → Fin (w n+1)}
    {tmp : ∀ n x r, Fin (3*(e n x r).size+2) → Fin (w n+1)}
    (out : Counter input d (fun n x r => (dst n x r).val))
    (pos : Formula.Scratch input d (fun n x r i =>
      ((StructExpr.location (e n x r) (src n x r) (dst n x r) (tmp n x r)).pos i).val)) :
    Indexed input d (missing p) (fun n x r =>
      (StructExpr.emit (Header p) (e n x r) (src n x r) (dst n x r) (tmp n x r)).map fields) :=
  (read.finish (formulaGates p) pos out reverseTag rfl).congr (by
    intro n x r _
    rw [StructExpr.emit,fields_finish _ _ rfl]
    rfl)
end Expression

def indexedSingle {src : ∀ n x r, ℕ → I n x r → ℕ} {dst : ∀ n x r, ℕ → O n x r → ℕ}
    {F : ∀ n x r, O n x r → Expr (I n x r)} {s t b : ∀ n, X n → List ℕ → ℕ}
    (read : Formula.Batch.Reader (formulaGates p) input d (missing p)
      (fun n x r => singleBatch p (F n x r) (src n x r) (dst n x r)))
    (source : Counter input d s) (target : Counter input d t) (base : Counter input d b)
    (wire : ∀ n x r, Wiring (I n x r) (O n x r) (single (F n x r)).Room (w n+1))
    (placed : ∀ n x r, r.length = d → Device.Placed (single (F n x r)) (wire n x r)
      (src n x r (s n x r)) (dst n x r (t n x r)) (b n x r)) :
    Indexed input d (missing p) (fun n x r =>
      ((single (F n x r)).emit (wire n x r) (Header p)).map fields) :=
  (read.emit reverseTag rfl source target base).congr (by
    intro n x r hr
    have a := single_realizes p (w n) (F n x r) (src n x r) (dst n x r)
      (s n x r) (t n x r) (b n x r)
    simpa only [Layers.run] using (a.emit _ (placed n x r hr)).symm)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
