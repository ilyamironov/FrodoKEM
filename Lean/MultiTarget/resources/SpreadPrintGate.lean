import SpreadCopy
import PresentPrintZero

/-! Emit a controlled transfer from counters for the six wire groups.
    Address bits occur in packed order, bracketed by the occupancy test
    and its inverse. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open AddressWire.Binary (encode encode_append)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d m : ℕ} {w : ℕ → ℕ}
    {e f t o : ∀ j, X j → List ℕ → Fin (w j+1)}
    {s v : ∀ j, X j → List ℕ → Fin m → Fin (w j+1)}

def transferPrint
    (enable : Counter input d (fun j x r => (e j x r).val))
    (first : Counter input d (fun j x r => (f j x r).val))
    (tag : Counter input d (fun j x r => (t j x r).val))
    (occ : Counter input d (fun j x r => (o j x r).val))
    (src : ∀ k, Counter input d (fun j x r => (s j x r k).val))
    (dst : ∀ k, Counter input d (fun j x r => (v j x r k).val)) :
    Script input d (fun j x r => encode (transfer p (e j x r) (f j x r) (t j x r)
      (o j x r) (s j x r) (v j x r))) :=
  let arm := Feed.ccxPrint (p:=p) (w:=w) (u:=f) (v:=o) (t:=e) first occ enable
  let copyTag := Present.cxPrint (p:=p) (w:=w) (u:=e) (v:=t) enable tag
  let payload := Feed.blockPrint (p:=p) (w:=w)
    (g:=fun j x r k => .legacy (.localGate (.ccx (e j x r) (s j x r k) (v j x r k))))
    (fun k => Feed.ccxPrint (p:=p) (w:=w) (u:=e)
      (v:=fun j x r => s j x r k) (t:=fun j x r => v j x r k) enable (src k) (dst k))
    (List.finRange m)
  (((arm.append copyTag).append payload).append arm).congr (by
    intro j x r _
    simp only [transfer,encode_append]
    simp only [encode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
