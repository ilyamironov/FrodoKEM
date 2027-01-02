import AddressBinary
import PackedPrintCost
import RoutePrintClock
import AddressWireInvoke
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

/-! A binary printer for an indexed raw-address query. The address
source is a family of uniform counters, one per pin. This is uniform
in the input index and never enumerates the possible addresses. -/
def head (j : Pin p) := [true,true,false] ++ pinBits j

def write (j : Pin p) (c : Counter input d v) :
    Script input d (fun i x r => head j ++ natBits (v i x r)) :=
  ((Script.fixed (head j)).append ((Script.cursor c [true]).append (.fixed [false]))).congr (by
    intro i x r _
    rw [copies_single]
    rfl)

variable (src : ∀ i, X i → List ℕ → Fin n → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))

def route (port : Fin n → Pin p) : (js : List (Fin n)) →
    Script input d (fun i x r => encode (transfers port (src i x r) js))
  | [] => .fixed []
  | j::js => (write (port j) (ctrl j)).append (route port js)

def invoke (port : Fin n → Pin p) (op : Bool) :
    Script input d (fun i x r =>
      let a := transfers port (src i x r) (List.finRange _)
      encode (a ++ [if op then Instr.queryH else Instr.queryT] ++ a)) :=
  let a := route src ctrl port (List.finRange _)
  ((a.append (.fixed [false,op])).append a).congr (by
    intro i x r _
    simp only [encode_append]
    cases op <;> rfl)

section
variable (src : ∀ i, X i → List ℕ → Fin (keyBits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))

def invokeT : Script input d (fun i x r => encode (AddressWire.invokeT (p:=p) (src i x r))) :=
  invoke (p:=p) src ctrl Sum.inl false
end

section
variable (src : ∀ i, X i → List ℕ → Fin (bits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))

def invokeH : Script input d (fun i x r => encode (AddressWire.invokeH (p:=p) (src i x r))) :=
  invoke (p:=p) src ctrl Sum.inr true
end

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
