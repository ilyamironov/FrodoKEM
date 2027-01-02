import ReaderRadix
import PulseMount
import DispatchAdaptivePoly
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
open Frodo Figure5Profile Figure5QuantumCPA Source Source.Adaptive.Readout
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Radix
local infixr:50 " <+> " => sum
local infixr:60 " <×> " => operands

def localGate (p : Profile) (w : ℕ) : Radix (Local (Frame p) w) :=
  let h : Radix (Frame p) := ⟨_,(Fintype.equivFin (Frame p)).symm⟩
  let i := fin w
  (i <+> i <×> i <+> i <×> i <×> i <+> i <+> i <+> i <+> h <×> i <+> h <×> h <×> i).transport
    (Local.proxyTypeEquiv _ _)

def code (p : Profile) (w u : ℕ) : Radix (Pulse.Code p w u) :=
  let ct : Radix (Cipher p) := ⟨_,(Fintype.equivFin (Cipher p)).symm⟩
  let d : Radix (Derive p) := ⟨_,(Fintype.equivFin (Derive p)).symm⟩
  let r : Radix (Field p) := ⟨_,(Fintype.equivFin (Field p)).symm⟩
  (localGate p (w+1) <+> unit <+> unit <+> unit <+> unit <+> unit <+> fin (w+1) <+>
    fin u <×> ct <+> unit <+> fin u <×> ct <×> optional d <+> unit <+> r).transport
      (Pulse.Code.proxyTypeEquiv p w u)

end Radix

/-- Index zero denotes no operation. Positive indices enumerate a
primitive and its record position, with position varying fastest. -/
def ordinal (p : Profile) (w u q : ℕ) :
    Fin (Fintype.card (Choice p w u q)) ≃ Choice p w u q :=
  ((Radix.product (Radix.code p w u) (Radix.fin (4*q+1))).optional).index

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
