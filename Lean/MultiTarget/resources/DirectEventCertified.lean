import DirectEventHardware

/-! Polynomial wire count, primitive cost and serialized length for every
source emitter, all public keys, both readout modes, and an arbitrary
public bound on the record count. These are bounds on the artifact. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open Hardware QuantumSparseStorage.SlotGates
variable {W U C N T : ℕ → ℕ}

theorem resources (p : Profile) (hw : Poly W) (hu : Poly U) (hc : Poly C)
    (hn : Poly N) (ht : Poly T) :
    (Poly fun i => spaceBudget p (W i) (U i) (C i) (N i) (T i)) ∧
    (Poly fun i => timeBudget p (W i) (U i) (C i) (T i)) := by
  have h := width_poly p hw hu hc ht
  obtain ⟨t,z⟩ := physical_poly p hw hu hc ht
  have a := h.mul (Poly.const (2*Record.checkCost p + 1))
  have e : Poly fun i => Physical.entryWidth p (W i) :=
    (Poly.const 1).add (((Poly.const 1).add
      (((Poly.const (frameWidth p)).add (hw.add (Poly.const 1))).add
        (Poly.const (1+addressWidth p)))).add (Poly.const (8*p.secBytes)))
  exact ⟨(h.add (hn.mul e)).add ((Poly.const 1).add
    ((((Poly.const 3).mul a).add (Poly.const 2)).add (h.add z))),
    (((Poly.const 78).mul a).add t).add ((Poly.const 78).mul a)⟩

theorem generated_poly (a : Family p U W) (hu : Poly U) (hc : Poly C) (hn : Poly N) :
    ∃ wires gates tokens : ℕ → ℕ, Poly wires ∧ Poly gates ∧ Poly tokens ∧
      ∀ (l : ℕ) [NeZero (U l)] (pubs : Fin (U l) → Pub p)
        (e : Physical.Entry p (W l)) (i : Option ℕ) (q : ℕ),
      let d := compileRead (U l) (C l) (N l) e i (output a l pubs)
      d.space ≤ wires l ∧ blockPhysical q (d.blockOps p) ≤ gates l ∧
        (d.tape p).length ≤ tokens l := by
  obtain ⟨s,t⟩ := resources p a.width_poly hu hc hn a.uniform.polynomial
  have h := t.add (Poly.const 1)
  refine ⟨_,_,_,s,h,(((Poly.const 3).mul s).add (Poly.const 6)).mul h,?_⟩
  intro l hu' pubs e i q d
  obtain ⟨r,z⟩ := device_bounds (u:=U l) (c:=C l) (n:=N l) e i _ (output_le a l pubs)
  exact ⟨z,(d.physical p q).trans (Nat.add_le_add_right r _),
    (d.length_bound p).trans (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ z) _) (Nat.add_le_add_right r _))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
