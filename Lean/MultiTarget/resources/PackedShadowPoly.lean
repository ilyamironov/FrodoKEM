import PackedShadowExample

/-! Standalone execution of the transform detector, allowing all bit
lengths to vary together. The coefficient seed and multiplication tensor
are charged once. The fresh header, header scratch and Horner scratch are
separate from the detector's work wires. Description length is a third
bound, independent of generator running time. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix
open PackedDetector (A anyOf anyOf_eval anyOf_nodes)
open BitRecord.Reply.Digest (bank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

def setup (p : Profile) (d : ℕ) := seedBits d (A p) + ((A p)^3 + 1)
def execTime (z : Packet p u c) (w d : ℕ) :=
  setup p d + blockPhysical d (ops z w)
def execSpace (z : Packet p u c) (w d : ℕ) :=
  setup p d + (portWidth p + (width z w + 1)) + (portWidth p + 1) + Horner.scratch p (2*d)
def timeBound (p : Profile) (u c d : ℕ) := setup p d + gateBound p u c d
def spaceBound (p : Profile) (u c w d : ℕ) :=
  setup p d + (portWidth p + wires p u c w) + (portWidth p + 1) + queryWork d (A p)

theorem charged (z : Packet p u c) (w d : ℕ) :
    execTime z w d ≤ timeBound p u c d ∧ execSpace z w d ≤ spaceBound p u c w d ∧
    (Demand.Binary.encode (Placement.tokens (ops z w))).length ≤ tokenBound p u c w := by
  refine ⟨Nat.add_le_add_left (primitives z w d) _,?_,serialized z w⟩
  rw [execSpace,wires_eq,spaceBound]
  refine Nat.add_le_add_left ((Horner.scratch_bound _ _).trans ?_) _
  have e := UniformGate.hash_cost p d
  unfold A
  omega

section
variable {P : ℕ → Profile} {U C W D : ℕ → ℕ}
    (hu : Poly U) (hc : Poly C) (hw : Poly W) (hd : Poly D)
    (hf : Poly fun i => (P i).secBytes * 8) (ha : Poly fun i => A (P i))
    (hp : Poly fun i => portWidth (P i))
    (Z : ∀ i, Packet (P i) (U i) (C i))

include hu hc hw hd hf ha hp in
theorem varying :
    Poly (fun i => execTime (Z i) (W i) (D i)) ∧
    Poly (fun i => execSpace (Z i) (W i) (D i)) ∧
    Poly (fun i => (Demand.Binary.encode (Placement.tokens (ops (Z i) (W i)))).length) := by
  have two := Poly.const 2
  have one := Poly.const 1
  have four := Poly.const 4
  have six := Poly.const 6
  have eight := Poly.const 8
  have nodesP : Poly (fun i => totalSize (P i) (U i) (C i)) :=
    ((hu.mul hc).mul (((eight.mul ha).add (four.mul hf)).add (Poly.const 18))).add one
  have wireP : Poly (fun i => wires (P i) (U i) (C i) (W i)) :=
    ((hp.add hw).add ((hu.mul hf).add (nodesP.add one))).add one
  have n := (hu.mul (hf.add eight)).add ((six.mul nodesP).add one)
  have bits := (((Poly.const 3).mul wireP).add six).mul (n.add one)
  have serializedP := bits.mul ((Poly.const 23).add (two.mul hp))
  obtain ⟨query,seed⟩ := finite_coins hd ha
  have fixed := seed.add ((ha.pow 3).add one)
  have perUser := (hf.add ((two.mul (localRate_poly hp)).add four)).add (two.mul query)
  have time := fixed.add (((hu.mul perUser).add (six.mul nodesP)).add two)
  have space := ((fixed.add (hp.add wireP)).add (hp.add one)).add query
  exact ⟨time.of_le (fun i => (charged (Z i) (W i) (D i)).1),
    space.of_le (fun i => (charged (Z i) (W i) (D i)).2.1),
    serializedP.of_le (fun i => (charged (Z i) (W i) (D i)).2.2)⟩

end

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
