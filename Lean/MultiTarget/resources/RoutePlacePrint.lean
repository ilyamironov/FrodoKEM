import RoutePlace
import MarkPrintBinary
import ReaderExpr

/-! Print a placed formula, allowing both its syntax and wire positions
to depend on the public packet and the enclosing loop registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (fields missing plan plan_size indexedEmit)
open PublicGen.MonitorPrint (chunk legacy)
open Routed.PulseEmit (local_instruction)
open private PublicGen.MonitorPrint.iterations from MonitorPrintIndexed
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {d : ℕ} {w : ℕ → ℕ}

def printLocals {g : ∀ j, X j → List ℕ → List (Local (Header p) (w j+1))}
    (b : Indexed input d (missing p) (fun j x r => (g j x r).map Routed.Joint.Switch.Focus.fields)) :
    Script input d (fun j x r => legacy ((g j x r).map Op.localGate)) :=
  let count := b.count.congr (g:=fun j x r => (g j x r).length) (by intros; rw [List.length_map])
  (Script.forCounter count (MarkPrint.record b)).congr (by
    intro i x r _
    apply PublicGen.MonitorPrint.iterations
    intro j hj
    simp only [Indexed.atPos,List.tail_cons,atReg,List.getElem?_cons_zero,Option.getD_some,
      Nat.zero_add,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some]
    exact congrArg chunk (local_instruction _))

def placePrint {I : ℕ → Type} {e : ∀ j, X j → List ℕ → Expr (I j)}
    {s : ∀ j, X j → List ℕ → I j → Fin (w j+1)}
    {t : ∀ j, X j → List ℕ → Fin (w j+1)}
    {tmp : ∀ j x r, Fin (3*(e j x r).size+2) → Fin (w j+1)}
    {base : ℕ → ℕ}
    (scan : Formula.Scanned input d (missing p) (fun j x r =>
      plan p (fun b => (s j x r b).val) (e j x r)))
    (out : Counter input d (fun j x r => (t j x r).val))
    (start : Counter input d (fun j _ _ => base j))
    (ht : ∀ j x r v, (tmp j x r v).val = base j + v.val) :
    Script input d (fun j x r => AddressWire.Binary.encode
      (place p (e j x r) (s j x r) (t j x r) (tmp j x r))) := by
  refine printLocals (p:=p) (w:=w)
    (g:=fun j x r => StructExpr.emit (Header p) (e j x r) (s j x r) (t j x r) (tmp j x r)) ?_
  refine indexedEmit (p:=p) (w:=w) (I:=fun j _ _ => I j)
    (src:=s) (e:=e) (dst:=t) (tmp:=tmp) scan out ?_
  apply (scan.bank start out).congr
  intro j x r _
  simp only [Formula.bank,plan_size,StructExpr.location]
  split
  · rename_i h; exact (ht j x r.tail ⟨atReg 0 r,h⟩).symm
  · rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
