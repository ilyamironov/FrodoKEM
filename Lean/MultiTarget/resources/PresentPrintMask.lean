import PresentMask
import PresentPrintZero

/-! Scan the fixed list of address coordinates in order. A public bit
selects whether the printer emits a gate for the current coordinate. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open AddressWire.Binary (encode encode_append)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8000

variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d m : ℕ} {w : ℕ → ℕ}
    {δ : ∀ j, X j → List ℕ → Bits m}

private def filterPrint {g : ∀ j, Fin m → AddressWire.Instr p (w j+1)}
    (one : ∀ k, Script input d (fun j _ _ => encode [g j k]))
    (readBit : ∀ k, Read input d (fun j z r => δ j z r k)) :
    (ks : List (Fin m)) → Script input d (fun j z r => encode ((ks.filter (δ j z r)).map (g j)))
  | [] => Script.fixed []
  | k :: ks =>
    let first := (readBit k).branch (body:=fun b j _ _ => if b then encode [g j k] else [])
      (by intro b; cases b; exact Script.fixed []; exact one k)
    (first.append (filterPrint one readBit ks)).congr (by
      intro j z r _
      cases h : δ j z r k with
      | false => simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,List.nil_append]
      | true =>
        simp only [List.filter_cons,h,ite_true,List.map_cons]
        exact (encode_append [g j k] ((ks.filter (δ j z r)).map (g j))).symm)

def maskPrint {addr : ∀ j, Fin m → Fin (w j+1)} {flag : ∀ j, Fin (w j+1)}
    (ctrl : Bool) (address : ∀ k, Counter input d (fun j _ _ => (addr j k).val))
    (out : Counter input d (fun j _ _ => (flag j).val))
    (readBit : ∀ k, Read input d (fun j z r => δ j z r k)) :
    Script input d (fun j z r => encode (mask p ctrl (addr j) (flag j) (δ j z r))) := by
  refine filterPrint (p:=p) (w:=w) (δ:=δ)
    (g:=fun j k => .legacy (.localGate (atom (Header p) ctrl (flag j) (addr j k))))
    ?_ readBit (List.finRange m)
  intro k
  cases ctrl
  · exact Feed.flipPrint (p:=p) (w:=w) (u:=fun j _ _ => addr j k) (address k)
  · exact cxPrint (p:=p) (w:=w) (u:=fun j _ _ => flag j)
      (v:=fun j _ _ => addr j k) out (address k)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
