import FeedGates
import FeedPrintGate
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


open UniformCircuit.Routine.Streaming
open AddressWire.Binary (encode encode_append)
variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d m : ℕ} {w : ℕ → ℕ}
    {b o v f g : ∀ j, X j → List ℕ → Fin (w j+1)}
    {s t : ∀ j, X j → List ℕ → Fin m → Fin (w j+1)}

/-- The outer two three-gate blocks are reverses of each other. -/
def bundlePrint
    (branch : Counter input d (fun j x r => (b j x r).val))
    (present : Counter input d (fun j x r => (o j x r).val))
    (valid : Counter input d (fun j x r => (v j x r).val))
    (left : Counter input d (fun j x r => (f j x r).val))
    (right : Counter input d (fun j x r => (g j x r).val))
    (source : ∀ k, Counter input d (fun j x r => (s j x r k).val))
    (target : ∀ k, Counter input d (fun j x r => (t j x r k).val)) :
    Script input d (fun j x r => encode (bundle p (b j x r) (o j x r) (v j x r)
      (f j x r) (g j x r) (s j x r) (t j x r))) :=
  let a := flipPrint (p:=p) (w:=w) (u:=b) branch
  let c := ccxPrint (p:=p) (w:=w) (u:=o) (v:=v) (t:=f) present valid left
  let e := ccxPrint (p:=p) (w:=w) (u:=b) (v:=f) (t:=g) branch left right
  let body := blockPrint (p:=p) (w:=w)
    (g:=fun j x r k => .legacy (.localGate (.ccx (g j x r) (s j x r k) (t j x r k))))
    (fun k => ccxPrint (p:=p) (w:=w) (u:=g)
      (v:=fun j x r => s j x r k) (t:=fun j x r => t j x r k) right (source k) (target k))
    (List.finRange m)
  (((a.append (c.append e)).append body).append (e.append (c.append a))).congr (by
    intro j x r _
    simp only [bundle,encode_append]
    simp only [AddressWire.Binary.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc])


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
