import PresentZero
import FeedPrintGate

/-! Uniform output for the reversible zero test. The address width fixes
the order of the rungs. Counters supply the wire positions for each size. -/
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
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d m : ℕ} {w : ℕ → ℕ}
    {u v : ∀ j, X j → List ℕ → Fin (w j+1)}

def cxPrint (a : Counter input d (fun j x r => (u j x r).val))
    (b : Counter input d (fun j x r => (v j x r).val)) :
    Script input d (fun j x r => encode (p:=p)
      [.legacy (.localGate (.cx (u j x r) (v j x r)))]) :=
  printLocals (p:=p) (w:=w) (g:=fun j x r => [.cx (u j x r) (v j x r)])
    (Indexed.single a b (Counter.const 0) (Read.const (Assembler.literal (p:=p) .cx)))

variable {addr : ∀ j, Fin m → Fin (w j+1)}
    {tmp : ∀ j, Fin (m+1) → Fin (w j+1)} {flag : ∀ j, Fin (w j+1)}
    (address : ∀ k, Counter input d (fun j _ _ => (addr j k).val))
    (scratch : ∀ k, Counter input d (fun j _ _ => (tmp j k).val))

def rungPrint (k : Fin m) :
    Script input d (fun j _ _ => encode (rung p (addr j) (tmp j) k)) :=
  let a := Feed.flipPrint (p:=p) (w:=w) (u:=fun j _ _ => addr j k) (address k)
  let c := Feed.ccxPrint (p:=p) (w:=w) (u:=fun j _ _ => addr j k)
    (v:=fun j _ _ => tmp j k.castSucc) (t:=fun j _ _ => tmp j k.succ)
    (address k) (scratch k.castSucc) (scratch k.succ)
  (a.append (c.append a)).congr (by
    intro j x r _
    simp only [rung,AddressWire.Binary.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil])

def rungsPrint : (ks : List (Fin m)) →
    Script input d (fun j _ _ => encode (ks.flatMap (rung p (addr j) (tmp j))))
  | [] => Script.fixed []
  | k :: ks =>
    let a := rungPrint (p:=p) (w:=w) (addr:=addr) (tmp:=tmp) address scratch k
    (a.append (rungsPrint ks)).congr (by
      intro j x r _
      rw [List.flatMap_cons,encode_append])

def zeroPrint (out : Counter input d (fun j _ _ => (flag j).val)) :
    Script input d (fun j _ _ => encode (zeroCode p (addr j) (tmp j) (flag j))) :=
  let seed := Feed.flipPrint (p:=p) (w:=w) (u:=fun j _ _ => tmp j 0) (scratch 0)
  let ladder := rungsPrint (p:=p) (w:=w) (addr:=addr) (tmp:=tmp) address scratch
  let toggle := cxPrint (p:=p) (w:=w) (u:=fun j _ _ => tmp j (Fin.last m))
    (v:=fun j _ _ => flag j) (scratch (Fin.last m)) out
  ((((seed.append (ladder (List.finRange m))).append toggle).append
    (ladder (List.finRange m).reverse)).append seed).congr (by
      intro j x r _
      simp only [zeroCode,encode_append])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
