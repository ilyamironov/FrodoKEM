import MarkLogic
import ReaderExpr
import ReaderObsArithmetic

/-! Read the expression using one loop over users for the request and
one loop over candidate owners. A nested loop tests for earlier matches.
The user count is supplied as a counter, including when it is zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf both eqBit)
open Routed.Joint.Switch.Focus (missing formulaGates plan plan_disj fixedFormula)
open Formula (Scanned)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {J : Type} [Fintype J] [Rank J] (p : Profile)
local notation "G" => formulaGates p
local notation "Z" => missing p

private theorem users_order (u : ℕ) :
    Rank.ordered (Fin u) = List.finRange u := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [Rank.ordered,List.getElem_ofFn,List.getElem_finRange]
    rfl

private theorem any_plan {I : Type} {u : ℕ} (src : I → ℕ) (f : Fin u → Expr I) :
    plan p src (anyOf f) = Formula.vector G (fun i => plan p src (f i)) := by
  rw [anyOf,users_order,plan_disj,List.finRange,List.map_ofFn]
  rfl

private def wireAt (i : ℕ) (j : J) := Rank.position j + Fintype.card J * i

private theorem user_plan {u : ℕ} (i : Fin u) (e : Expr J) :
    plan p (fun q => (source u q).val) (atUser i e) = plan p (wireAt i.val) e := by
  induction e with
  | var => rfl
  | bit => rfl
  | lut f a b c ha hb hc => rw [atUser,plan,ha,hb,hc,plan]

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {pos : ∀ n, X n → List ℕ → ℕ}

private def user_reader (idx : Counter input d pos) (e : Expr J) :
    Scanned input d Z (fun n x r => plan p (wireAt (pos n x r)) e) :=
  fixedFormula p (src:=fun n x r => wireAt (pos n x r))
    (fun j => (Counter.const (Rank.position j)).add ((Counter.const (Fintype.card J)).mul idx)) e

private def conjReader {f g : ∀ n, X n → List ℕ → Formula.Plan (Token p)}
    (l : Scanned input d Z f) (r : Scanned input d Z g) :
    Scanned input d Z (fun n x s => Formula.lut G (fun a b _ => a && b)
      (f n x s) (g n x s) (Formula.bit G false)) :=
  Scanned.lut G (Read.const (fun a b _ => a && b)) l r (Scanned.bit G (Read.const false))

/-- Generate the exact wiring plan of the parameterized marker. The
innermost context has the candidate index in register 3 and the
competitor index in register 1. -/
def reader (t : Test J) (U : ℕ → ℕ) (count : Counter input d (fun n _ _ => U n)) :
    Scanned input d Z (fun n _ _ => plan p (fun q => (source (U n) q).val)
      (expression t (U n))) := by
  let idx := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let prior := Counter.reg (input:=input) (d:=d+4) ⟨1,by omega⟩
  let owner := Counter.reg (input:=input) (d:=d+4) ⟨3,by omega⟩
  let request := Scanned.vector G count (user_reader p idx t.ask)
  let before := Scanned.bit G (zero:=Z) (Read.lt prior owner)
  let earlierMatch := Scanned.vector G (count.weakenBy 2)
    (conjReader p before (user_reader p prior t.matchesRow))
  let off := Scanned.bit G (input:=input) (d:=d+2) (zero:=Z) (Read.const false)
  let unique := Scanned.lut G (Read.const (fun a _ _ => decide (a = false))) earlierMatch off off
  let ownerMatch := conjReader p (user_reader p idx t.matchesRow)
    (conjReader p (user_reader p idx t.ciphertext) unique)
  refine (conjReader p request (Scanned.vector G count ownerMatch)).congr ?_
  intro n x r _
  simp only [expression,first,earlier,both,eqBit,plan,any_plan,user_plan]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
