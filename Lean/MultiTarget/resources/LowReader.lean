import LowTests
import MarkReader
import RoutePlacePrint

/-! The summary formula reads a packed block of three bits per user.
The block and its scratch area can start at independently computed offsets. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf both eqBit)
open Routed.Joint.Switch.Focus (missing formulaGates plan fixedFormula)
open Formula (Scanned)
open private Mark.any_plan Mark.conjReader Mark.wireAt from MarkReader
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

private theorem shifted_plan {u : ℕ} (l : ℕ) (i : Fin u) (e : Expr J) :
    plan p (fun q => l + (source u q).val) (atUser i e) =
    plan p (fun j => l + Mark.wireAt i.val j) e := by
  induction e with
  | var => rfl
  | bit => rfl
  | lut f a b c ha hb hc => rw [atUser,plan,ha,hb,hc,plan]

variable {X : ℕ → Type} {input : ∀ j, X j → List Bool} {d : ℕ}
    {pos : ∀ j, X j → List ℕ → ℕ} {L : ℕ → ℕ}

private def shifted_user (offset : Counter input d (fun j _ _ => L j))
    (idx : Counter input d pos) (e : Expr J) :
    Scanned input d Z (fun j x r => plan p (fun b => L j + Mark.wireAt (pos j x r) b) e) :=
  fixedFormula p (src:=fun j x r b => L j + Mark.wireAt (pos j x r) b)
    (fun b => offset.add ((Counter.const (Rank.position b)).add
      ((Counter.const (Fintype.card J)).mul idx))) e

def reader (t : Test J) (U : ℕ → ℕ) (count : Counter input d (fun j _ _ => U j))
    (offset : Counter input d (fun j _ _ => L j)) :
    Scanned input d Z (fun j _ _ => plan p (fun q => L j + (source (U j) q).val)
      (expression t (U j))) := by
  let idx := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let prior := Counter.reg (input:=input) (d:=d+4) ⟨1,by omega⟩
  let owner := Counter.reg (input:=input) (d:=d+4) ⟨3,by omega⟩
  let here := shifted_user (J:=J) p (L:=L) (offset.weakenBy 2) idx
  let request := Scanned.vector G count (here t.ask)
  let before := Scanned.bit G (zero:=Z) (Read.lt prior owner)
  let earlierMatch := Scanned.vector G (count.weakenBy 2)
    (Mark.conjReader p before (shifted_user p (L:=L) (offset.weakenBy 4) prior t.matchesRow))
  let off := Scanned.bit G (input:=input) (d:=d+2) (zero:=Z) (Read.const false)
  let unique := Scanned.lut G (Read.const (fun a _ _ => decide (a = false))) earlierMatch off off
  let ownerMatch := Mark.conjReader p (here t.matchesRow) (Mark.conjReader p (here t.ciphertext) unique)
  refine (Mark.conjReader p request (Scanned.vector G count ownerMatch)).congr ?_
  intro j x r _
  simp only [expression,first,earlier,both,eqBit,plan,Mark.any_plan,shifted_plan]
  rfl

/-- Print the placed summary, including the reversal of the formula computation. -/
def summaryPrint (U : ℕ → ℕ) {w base : ℕ → ℕ}
    {s : ∀ j, X j → List ℕ → Fin (U j) × Fin 3 → Fin (w j+1)}
    {t : ∀ j, X j → List ℕ → Fin (w j+1)}
    {tmp : ∀ j, X j → List ℕ → Fin (3*(expression tests (U j)).size+2) → Fin (w j+1)}
    (count : Counter input d (fun j _ _ => U j))
    (offset : Counter input d (fun j _ _ => L j))
    (out : Counter input d (fun j x r => (t j x r).val))
    (start : Counter input d (fun j _ _ => base j))
    (hs : ∀ j x r q, (s j x r q).val = L j + (source (U j) q).val)
    (ht : ∀ j x r v, (tmp j x r v).val = base j + v.val) :
    Script input d (fun j x r => AddressWire.Binary.encode
      (Route.place p (expression tests (U j)) (s j x r) (t j x r) (tmp j x r))) := by
  refine Route.placePrint (p:=p) (w:=w) (I:=fun j => Fin (U j) × Fin 3)
    (e:=fun j _ _ => expression tests (U j)) (s:=s) (t:=t) (tmp:=tmp) ?_ out start ht
  apply (reader p tests U count offset).congr
  intro j x r _
  simp only [hs]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
