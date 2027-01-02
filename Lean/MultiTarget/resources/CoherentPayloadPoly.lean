import CoherentPayloadBudget
import CoherentPayloadWidth

/-! All profile dimensions can vary with the family index. The clock
tracks a pass, relative tick and next record in public-sized registers.
No term below involves a count of possible records or data values. -/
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


variable {P : ℕ → Profile} {W U C B N : ℕ → ℕ}
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hb : Poly B) (hn : Poly N)
    (hp : Poly fun i => portWidth (P i)) (hs : Poly fun i => 8*(P i).seedSEBytes)
    (hf : Poly fun i => 8*(P i).secBytes) (hl : Poly fun i => latchWidth (P i))
    (hr : Poly fun i => replyWidth (P i)) (ha : Poly fun i => addressWidth (P i))

include hw hu hc hb hn hp hs hf hl hr ha in
theorem lengths_poly :
    Poly (fun i => payloadWidth (P i) (W i) (U i) (B i)) ∧
    Poly (fun i => cellWidth (P i) (W i) (U i) (C i) (B i) (N i)) ∧
    Poly (fun i => bill (P i) (W i) (U i) (C i) (B i) (N i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have payload : Poly (fun i => payloadWidth (P i) (W i) (U i) (B i)) := by
    simp only [payloadWidth,Pulse.Payload.frame_bits]
    exact Pulse.Payload.width_poly (hp.add hs) hl ha hf hw hu hb
  have clock : Poly (fun i => clockWidth (B i)) :=
    (two.mul ((hb.add one).add one)).mul ((hb.add one).mul (hb.add one))
  have slots := hu.mul hc
  have work := hw.add one
  have route : Poly (fun i => routeSize (P i) (W i) (U i) (C i)) :=
    ((slots.mul ((hl.mul two).add two)).add ((work.mul (work.mul work)).mul three)).add
      (Poly.const 20)
  have gate := (slots.mul ((hl.mul two).add (Poly.const 7))).add (Poly.const 15)
  have charge := gate.add ((clock.mul (route.add two)).add two)
  have bank := ((((three.mul work).add hu).add hr).add one).add hl
  have answer := two.add (work.add (hu.add (hl.add (one.add ha))))
  have tag := (Poly.const 4).add ((one.add ha).add hr)
  have log := ((two.mul hn).add two).mul tag
  have flags := (hn.add one).add (one.add (slots.add (slots.add answer)))
  have regs := one.add (bank.add (log.add flags))
  have cells := regs.add (clock.add payload)
  exact ⟨payload,cells,cells.mul ((two.mul charge).add one)⟩

include hw hu hc hb hn hp hs hf hl hr ha in
theorem varying :
    Poly (fun i => time (P i) (W i) (U i) (C i) (B i) (N i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (C i) (B i) (N i)) := by
  obtain ⟨payload,cells,charge⟩ := lengths_poly hw hu hc hb hn hp hs hf hl hr ha
  have count := hn.add (Poly.const 1)
  have two := Poly.const 2
  have three := Poly.const 3
  have rate := Poly.const 78
  have last := payload.mul three
  exact ⟨(count.mul (two.mul (rate.mul charge))).add (rate.mul last),
    (count.mul (((three.mul charge).add two).add cells)).add ((three.mul last).add two)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
