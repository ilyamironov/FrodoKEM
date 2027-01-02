import CoherentPayloadPoly
import PackedShadowNumbers

/-! The full sweep has four ticks per unit of source clock. The
following identities expand the conservative control budget. Neither
the clock nor a user count is fixed to a particular numerical value. -/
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



def clock640 (q : ℕ) := 2*(4*q+2)*(4*q+1)^2
def payload640 (w u q : ℕ) := 894431 + 3*w + u + 4*q
def cells640 (w u c q : ℕ) := 1286455 + 7*w + 3*u + 157329*q + 2*u*c + clock640 q
def unit640 (w u c q : ℕ) :=
  156039*u*c + 17 + clock640 q * (156034*u*c + 3*(w+1)^3 + 22)
def bill640 (w u c q : ℕ) := cells640 w u c q * (2*unit640 w u c q + 1)

theorem dimensions640 (g : KEM.Generator) (w u c q : ℕ) :
    let p := Shadow.standard .l640 g
    payloadWidth p w u (4*q) = payload640 w u q ∧
    cellWidth p w u c (4*q) q = cells640 w u c q ∧
    unitSize p w u c (4*q) = unit640 w u c q := by
  intro p
  have hp : portWidth p = 407619 := congrArg (fun v => v.2.2.1) (Shadow.frodo640 g)
  have hframe : frameWidth p = 407875 := by rw [Pulse.Payload.frame_bits,hp]; rfl
  have hdim : p.n = 640 := rfl
  have hdig : p.d = 15 := rfl
  have hsalt : p.saltBytes = 32 := rfl
  have hf : p.secBytes = 16 := rfl
  have hl : latchWidth p = 78016 := by
    unfold latchWidth
    rw [hdim,hdig,hsalt]
  have hr : replyWidth p = 78145 := by
    unfold replyWidth Profile.packedBytes
    rw [hdim,hdig,hsalt,hf]
  have hd : addressWidth p = 512 := by
    unfold addressWidth
    rw [hsalt,hf]
  have a : payloadWidth p w u (4*q) = payload640 w u q := by
    unfold payloadWidth Pulse.Payload.width payload640
    rw [hframe,hl,hd,hf]
    ring
  have hclock : clockWidth (4*q) = clock640 q := by unfold clockWidth clock640; ring
  refine ⟨a,?_,?_⟩
  · unfold cellWidth cells640
    rw [a,hclock]
    unfold registerWidth Compact.wires answerWidth payload640
    rw [hl,hr,hd]
    ring
  · unfold unitSize gateSize routeSize unit640
    rw [hl,hclock]
    ring

theorem bound640 (g : KEM.Generator) (w u c q : ℕ) :
    let p := Shadow.standard .l640 g
    let z := bill640 w u c q
    let y := payload640 w u q
    Fintype.card (Pulse.Payload.Pin p w u (4*q)) = y ∧
    time p w u c (4*q) q = 156*(q+1)*z + 234*y ∧
    space p w u c (4*q) q = (q+1)*(3*z+2+cells640 w u c q) + 9*y + 2 := by
  intro p z y
  obtain ⟨a,hc,hu⟩ := dimensions640 g w u c q
  have hz : bill p w u c (4*q) q = z := by rw [bill,hc,hu]; rfl
  refine ⟨(cardPayload ..).trans a,?_,?_⟩
  · rw [time,hz,a]
    unfold y
    ring
  · rw [space,hz,a,hc]
    unfold y
    ring

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
