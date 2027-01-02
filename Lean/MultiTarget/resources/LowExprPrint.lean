import LowExprGates
import PresentPrintZero

/-! Uniform binary printing for fixed formulas on variable wire layouts.
Each position is supplied by a counter over the packet and loop registers.
The list recursion builds one finite script for the fixed symbolic tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open AddressWire.Binary (encode encode_append)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d : ℕ} {w : ℕ → ℕ} {I A : Type}

def onePrint (p : Profile) {f : ∀ j, X j → List ℕ → A → Fin (w j+1)}
    (cnt : ∀ i, Counter input d (fun j x r => (f j x r i).val)) (g : Gate A) :
    Script input d (fun j x r => encode (p:=p)
      [.legacy (.localGate (g.lower (Header p) (f j x r)))]) := by
  cases g with
  | x t =>
    exact Route.Feed.flipPrint (p:=p) (w:=w)
      (u:=fun j x r => f j x r t) (cnt t)
  | cx i t =>
    exact Route.Present.cxPrint (p:=p) (w:=w)
      (u:=fun j x r => f j x r i) (v:=fun j x r => f j x r t) (cnt i) (cnt t)
  | ccx i k t =>
    exact Route.Feed.ccxPrint (p:=p) (w:=w)
      (u:=fun j x r => f j x r i) (v:=fun j x r => f j x r k)
      (t:=fun j x r => f j x r t) (cnt i) (cnt k) (cnt t)

def tapePrint (p : Profile) {f : ∀ j, X j → List ℕ → A → Fin (w j+1)}
    (cnt : ∀ i, Counter input d (fun j x r => (f j x r i).val)) :
    (gs : List (Gate A)) → Script input d (fun j x r => encode (p:=p)
      (((gs.map (Gate.lower (Header p) (f j x r))).map Op.localGate).map
        AddressWire.Instr.legacy))
  | [] => Script.fixed []
  | g :: gs => ((onePrint p (w:=w) (f:=f) cnt g).append (tapePrint p cnt gs)).congr (by
      intro j x r _
      simp only [List.map_cons,encode,List.flatMap_cons,List.flatMap_nil,List.append_nil])

def print (p : Profile) (e : Expr I)
    {s : ∀ j, X j → List ℕ → I → Fin (w j+1)}
    {t : ∀ j, X j → List ℕ → Fin (w j+1)}
    {tmp : ∀ j, X j → List ℕ → Fin (4 * height e) → Fin (w j+1)}
    (scan : ∀ i, Counter input d (fun j x r => (s j x r i).val))
    (out : Counter input d (fun j x r => (t j x r).val))
    (bank : ∀ i, Counter input d (fun j x r => (tmp j x r i).val)) :
    Script input d (fun j x r => encode
      (((emit (Header p) e (s j x r) (t j x r) (tmp j x r)).map Op.localGate).map
        (AddressWire.Instr.legacy (p:=p)))) := by
  refine tapePrint p (w:=w)
    (f:=fun j x r => Sum.elim (s j x r) (fun i => i.elim (t j x r) (tmp j x r)))
    ?_ (template e)
  rintro (i|(_|i))
  · exact scan i
  · exact out
  · exact bank i

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
