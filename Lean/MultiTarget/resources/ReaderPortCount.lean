import DirectEventBits
import StreamPacket
import ReaderWindow

namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit Games
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C) (d : ℕ)

abbrev Query (p : Profile) := Source.Cipher p × Option (Derive p)

def addressCount (p : Profile) (sz : Sizes U C) (d : ℕ) :
    Counter (packetInput p U C true) d (fun n _ _ => Fintype.card (Address p (U n) (C n))) :=
  let u : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let c : Counter (packetInput p U C true) d (fun n _ _ => C n) :=
    (Counter.unary sz.caps 1).congr (fun _ _ _ _ => one_mul _)
  (((u.mul c).add (u.mul (Counter.const (Fintype.card (Query p))))).add (Counter.const 1)).congr (by
    intros
    simp only [Address,Query,Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_option,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin])

def portCount :
    Counter (packetInput p U C true) d (fun n _ _ => Fintype.card (PortBit p (W n) (U n) (C n))) :=
  let u : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let c : Counter (packetInput p U C true) d (fun n _ _ => C n) :=
    (Counter.unary sz.caps 1).congr (fun _ _ _ _ => one_mul _)
  let w : Counter (packetInput p U C true) d (fun n _ _ => W n) :=
    (Counter.unary a.widthGen 1).congr (fun _ _ _ _ => one_mul _)
  let addr := (addressCount p sz d).mul (Counter.const (Fintype.card (Data p)))
  let slots := (u.mul c).mul (Counter.const (Fintype.card (Derive p ⊕ Final p)))
  let endPort := (Counter.const (Fintype.card (Flag p))).add
    ((w.add (Counter.const 1)).add (Counter.const (Fintype.card Unit)))
  (addr.add (slots.add endPort)).congr (by
    intros
    simp only [PortBit,Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin])

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
