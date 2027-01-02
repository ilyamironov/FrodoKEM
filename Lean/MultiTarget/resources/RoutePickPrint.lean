import RouteFirst
import MarkReader

/-! A uniform reader for the two tests used to decode a one-hot field.
The two public loops enumerate all candidates and all earlier candidates
in index order, including the all-zero fallback case for index zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (anyOf both either eqBit)
open Routed.Joint.Switch.Focus (missing formulaGates plan)
open Formula (Scanned)
open private Mark.any_plan from MarkReader
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool} {d : ℕ}
  {N : ℕ → ℕ} [∀ j, NeZero (N j)]
  {I : ℕ → Type} {s : ∀ j, X j → List ℕ → I j → ℕ} {f : ∀ j, Fin (N j) → I j}
  {v : ∀ j, X j → List ℕ → Fin (N j)}
local notation "G" => formulaGates p
local notation "Z" => missing p

def pickReader (count : Counter input d (fun j _ _ => N j))
    (idx : Counter input d (fun j x r => (v j x r).val))
    (atV : Counter input d (fun j x r => s j x r (f j (v j x r))))
    {g : ∀ j, X j → List ℕ → ℕ} (atK : Counter input (d+2) g)
    (ok : ∀ j x r k (i : Fin (N j)), g j x (k::i.val::r) = s j x r (f j i)) :
    Scanned input d Z (fun j x r => plan p (s j x r) (pick (f j) (v j x r))) := by
  let reg := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let prev := Scanned.bit G (zero:=Z) (Read.lt reg (idx.weakenBy 2))
  let line := Scanned.leaf G (zero:=Z) atK
  let off := Scanned.bit G (input:=input) (d:=d) (zero:=Z) (Read.const false)
  let neg := Read.const (input:=input) (d:=d) (fun (x _ _ : Bool) => decide (x = false))
  let conj := fun (x y _ : Bool) => x && y
  let left : Scanned input d Z (fun j x r => plan p (s j x r)
      (anyOf fun i : Fin (N j) => both (.bit (decide (i.val < (v j x r).val))) (.var (f j i)))) :=
    (Scanned.vector G count (Scanned.lut G (Read.const conj) prev line
      (Scanned.bit G (Read.const false)))).congr (by
        intro j x r _
        rw [Mark.any_plan]
        apply congrArg (Formula.vector G)
        funext i
        simp only [Formula.rows,ok,atReg,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,List.drop_succ_cons,List.drop_zero]
        rfl)
  let all : Scanned input d Z (fun j x r => plan p (s j x r)
      (anyOf fun i : Fin (N j) => Expr.var (f j i))) :=
    (Scanned.vector G count line).congr (by
      intro j x r _
      rw [Mark.any_plan]
      apply congrArg (Formula.vector G)
      funext i
      simp only [Formula.rows,ok]
      rfl)
  let zero := Scanned.bit G (zero:=Z) ((Read.lt idx (Counter.const 1)).congr
    (g:=fun j x r => decide ((v j x r).val = 0)) (by intros; simp))
  exact Scanned.lut G (Read.const (fun x y _ => x || y))
    (Scanned.lut G (Read.const conj) (Scanned.leaf G atV) (Scanned.lut G neg left off off) off)
    (Scanned.lut G (Read.const conj) zero (Scanned.lut G neg all off off) off)
    off

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
