import WideReadMeter
import BitSparseCost

/-! Diagonal polynomial bounds. All represented data sizes may grow,
including the row and reply lengths and the number of coefficients. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}
open Structural.Control StructPort.Route

section
variable {P : ℕ → Profile} {U C W Q K D : ℕ → ℕ}
    (hu : Poly U) (hc : Poly C) (hw : Poly W) (hq : Poly Q)
    (hk : Poly K) (hd : Poly D)
    (hf : Poly fun i => 8 * (P i).secBytes)
    (hs : Poly fun i => 8 * (P i).seedSEBytes)
    (hz : Poly fun i => 8 * (P i).saltBytes)
    (hr : Poly fun i => rowBits (P i)) (ha : Poly fun i => A (P i))
    (hl : Poly fun i => latchWidth (P i)) (hb : Poly fun i => replyWidth (P i))
    (he : Poly fun i => addressWidth (P i))

include hu hc hw hq hl hb he in
theorem controller_poly :
    Poly (fun i => Packed.answerWidth (P i) (W i) (U i)) ∧
    Poly (fun i => Packed.totalTime (P i) (W i) (U i) (C i) (Q i)) ∧
    Poly (fun i => Packed.scratch (P i) (W i) (U i) (C i) (Q i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have localW : Poly fun i => Compact.wires (P i) (W i) (U i) :=
    ((((three.mul (hw.add one)).add hu).add hb).add one).add hl
  have output : Poly fun i => Packed.answerWidth (P i) (W i) (U i) :=
    two.add ((hw.add one).add (hu.add (hl.add (one.add he))))
  have tag := (Poly.const 4).add ((one.add he).add hb)
  have slots := hu.mul hc
  have bank := (hq.add one).add (one.add (slots.add (slots.add output)))
  have reg : Poly fun i => Packed.registerWidth (P i) (W i) (U i) (C i) (Q i) :=
    one.add (localW.add ((((two.mul hq).add two).mul tag).add bank))
  have first := reg.mul (Poly.const 9)
  have gateP := (slots.mul ((hl.mul two).add (Poly.const 7))).add (Poly.const 15)
  have stageP := reg.mul ((two.mul gateP).add one)
  have lastP := output.mul (Poly.const 5)
  have rate := Poly.const 78
  have steps := (hq.mul (two.mul (rate.mul stageP))).add (rate.mul lastP)
  have work := (hq.mul (((three.mul stageP).add two).add reg)).add ((three.mul lastP).add two)
  exact ⟨output,(two.mul (rate.mul first)).add steps,
    ((three.mul first).add two).add (reg.add work)⟩

include hu hc hw hq hk hd hf hs hz hr ha hl hb he in
theorem varying :
    Poly (fun i => Shadow.setup (P i) (D i) +
      time (P i) (W i) (U i) (C i) (Q i) (D i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (C i) (Q i) (K i) (D i) +
      (portWidth (P i) + 3)) ∧
    Poly (fun i => operations (P i) (W i) (U i) (C i) (Q i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have four := Poly.const 4
  have six := Poly.const 6
  have eight := Poly.const 8
  have rate := Poly.const 78
  have field : Poly (fun i => (P i).secBytes*8) := by simpa only [Nat.mul_comm 8] using hf
  have salt : Poly (fun i => (P i).saltBytes*8) := by simpa only [Nat.mul_comm 8] using hz
  have port : Poly (fun i => portWidth (P i)) :=
    ((one.add (hs.add hs)).add hr).add (ha.add field)
  obtain ⟨ctrlWidth,ctrlTime,ctrlSpace⟩ := controller_poly hu hc hw hq hl hb he
  obtain ⟨query,seed⟩ := finite_coins hd ha
  have setupP := seed.add ((ha.pow 3).add one)
  have perUser := (field.add ((two.mul (localRate_poly port)).add four)).add (two.mul query)
  have nodes := ((hu.mul hc).mul (((eight.mul ha).add (four.mul field)).add (Poly.const 18))).add one
  have transformP := ((hu.mul perUser).add (six.mul nodes)).add two
  have lengthP := (hu.mul (field.add eight)).add ((six.mul nodes).add one)
  have slot := (two.mul ((((field.add hf).add salt).add hl).add field)).add (Poly.const 11)
  have users := hu.mul (((hu.mul hc).mul (slot.add one)).add two)
  have checkP := (two.mul ((users.add ((hw.add one).mul two)).add four)).add one
  have addr := ha.mul ((two.mul ((hu.mul two).add one)).add one)
  have cost := (((rate.mul addr).add query).add (rate.mul checkP)).add two
  have raw : Poly (fun i => Shadow.raw (P i) (span (P i) (W i) (Q i) (K i))) := by
    unfold Shadow.raw span
    simp only [BitSparse.allocated_bits]
    exact BitSparse.allocation_poly hs hf hz hr ha hw hq hk
  have det := ha.add (((three.mul addr).add two).add ((three.mul checkP).add two))
  have tail := ctrlWidth.add (one.add (field.add (ctrlSpace.add ((nodes.add one).add det))))
  have wire := (raw.add ((hu.mul field).add tail)).add one
  have work := (((setupP.add (port.add wire)).add (port.add one)).add query).add (port.add three)
  exact ⟨setupP.add ((transformP.add ctrlTime).add cost),work,
    ((((lengthP.add ctrlTime).add (rate.mul addr)).add one).add (rate.mul checkP))⟩
end

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
