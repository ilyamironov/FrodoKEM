import AddressPrintLegacy
import AddressPrintCost
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (line encode natBits pinBits encode_append)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n d : ℕ} {W : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {v : ∀ i, X i → List ℕ → ℕ}
open StructPort
variable {D : Type} {e : Header p ≃ D × UniformGate.Bits n} (f : Router e)
    (dst : ∀ i, X i → List ℕ → (Fin n ↪ Fin (W i+1)))
    (toDst : ∀ j, Counter input d (fun i x r => (dst i x r j).val))

/-! Route each bit of a possibly noncontiguous reply register by a
three-instruction SWAP, with one exchange before and one after the
addressed query. No reply wire is enumerated by its possible values. -/
def single (j : Fin n) : Script input d
    (fun i x r => encode (Bridge.swap f (dst i x r) j)) :=
  let put := replyPrint true (f.pin j) (pos:=fun i x r => dst i x r j) (toDst j)
  let get := replyPrint false (f.pin j) (pos:=fun i x r => dst i x r j) (toDst j)
  ((put.append get).append put).congr (by
    intro i x r _
    simp only [Bridge.swap,Bridge.drive,Bridge.tap,encode,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.append_nil]
    rfl)

def sweep : (js : List (Fin n)) → Script input d
    (fun i x r => encode (Bridge.sweep f (dst i x r) js))
  | [] => .fixed []
  | j::js => ((single f dst toDst j).append (sweep js)).congr (by
      intro i x r _
      rw [Bridge.sweep,Bridge.sweep,List.flatMap_cons,encode_append])

def exchange : Script input d (fun i x r => encode (Bridge.exchange f (dst i x r))) :=
  sweep f dst toDst (List.finRange _)

section
variable (src : ∀ i, X i → List ℕ → Fin (keyBits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))
    (dst : ∀ i, X i → List ℕ → (Fin (rowBits p) ↪ Fin (W i+1)))
    (toDst : ∀ j, Counter input d (fun i x r => (dst i x r j).val))

def lookupT : Script input d (fun i x r =>
    encode (Bridge.lookupT (p:=p) (src i x r) (dst i x r))) :=
  let a := exchange (sharedRouter p) dst toDst
  ((a.append (invokeT (p:=p) src ctrl)).append a).congr (by
    intro i x r _
    rw [Bridge.lookupT,encode_append,encode_append])
end

section
variable (src : ∀ i, X i → List ℕ → Fin (bits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))
    (dst : ∀ i, X i → List ℕ → (Fin (p.secBytes*8) ↪ Fin (W i+1)))
    (toDst : ∀ j, Counter input d (fun i x r => (dst i x r j).val))

def lookupH : Script input d (fun i x r =>
    encode (Bridge.lookupH (p:=p) (src i x r) (dst i x r))) :=
  let a := exchange (hashRouter p) dst toDst
  ((a.append (invokeH (p:=p) src ctrl)).append a).congr (by
    intro i x r _
    rw [Bridge.lookupH,encode_append,encode_append])
end

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
