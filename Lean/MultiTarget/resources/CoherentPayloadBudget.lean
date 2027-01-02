import CoherentPayloadRoute
import PackedEvalCost

/-! Compact clock and controller dimensions for the full tick selector.
Each clean reversible row charges its forward and inverse traversals,
with the final result copied to a separate payload register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}


def payloadWidth (p : Profile) (w u b : ℕ) :=
  Pulse.Payload.width (frameWidth p) (latchWidth p) (addressWidth p) (8*p.secBytes) w u b

def clockWidth (b : ℕ) := (2*((b+1)+1))*((b+1)*(b+1))

def cellWidth (p : Profile) (w u c b n : ℕ) :=
  registerWidth p w u c n + (clockWidth b + payloadWidth p w u b)

def unitSize (p : Profile) (w u c b : ℕ) :=
  gateSize p u c + (clockWidth b * (routeSize p w u c + 2) + 2)

def bill (p : Profile) (w u c b n : ℕ) :=
  cellWidth p w u c b n * (2*unitSize p w u c b + 1)

def time (p : Profile) (w u c b n : ℕ) :=
  (n+1)*(2*(78*bill p w u c b n)) + 78*(payloadWidth p w u b * 3)

def space (p : Profile) (w u c b n : ℕ) :=
  (n+1)*((3*bill p w u c b n + 2)+cellWidth p w u c b n)+(3*(payloadWidth p w u b * 3)+2)

theorem cardTime (b : ℕ) : Fintype.card (Time b) = clockWidth b := by
  simp only [Time,Pulse.Phase,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,clockWidth]

theorem cardPayload (p : Profile) (w u b : ℕ) :
    Fintype.card (Pulse.Payload.Pin p w u b) = payloadWidth p w u b :=
  Pulse.Payload.pin_count p w u b

theorem cardChannel (p : Profile) (w u b : ℕ) :
    Fintype.card (Channel p w u b) = clockWidth b + payloadWidth p w u b :=
  (Fintype.card_sum ..).trans (congrArg₂ Nat.add (cardTime b) (cardPayload p w u b))

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
