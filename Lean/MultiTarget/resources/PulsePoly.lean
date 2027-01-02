import PulseCosts
import DirectEventCertified
import DispatchAdaptivePoly
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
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
open Control.Structural (Pass Inst tick)
open NormalForm.BitCircuit Hardware QuantumSparseStorage.Reversible
variable {b k d : ℕ}

variable {W U C N T B : ℕ → ℕ}

theorem charges (p : Profile) (hw : Poly W) (hu : Poly U) (hc : Poly C) (hb : Poly B)
    (ht : Poly T) :
    (Poly fun i => room p (W i) (U i) (C i) (B i) (T i)) ∧
    (Poly fun i => time p (W i) (U i) (C i) (B i) (T i)) := by
  have cp : Poly fun i => count (B i) := by
    unfold count Time Phase
    simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    have a := hb.add (Poly.const 1)
    exact ((Poly.const _).mul (a.add (Poly.const 1))).mul (a.mul a)
  have wi := (width_poly p hw hu hc ht).add (cp.add (Poly.const 1))
  have hk := key_poly p hw hu hc
  have r := (hk.mul (Poly.const 11)).add (Poly.const 1)
  have pb := ((Poly.const (Record.checkCost p)).add r).add
    (((hk.mul cp).mul (Poly.const 11)).add (Poly.const 2))
  have pr := wi.mul (((Poly.const 2).mul pb).add (Poly.const 1))
  have z := ht.add (Poly.const 1)
  exact ⟨(z.mul ((((Poly.const 3).mul pr).add (Poly.const 2)).add wi)).add (Poly.const 11),
    (z.mul ((Poly.const 2).mul ((Poly.const 78).mul pr))).add (Poly.const 234)⟩

def space (p : Profile) (w u c b n t : ℕ) :=
  spaceBudget p w u c n t + room p w u c b t

theorem generated (a : Family p U W) (hu : Poly U) (hc : Poly C) (hn : Poly N) (hb : Poly B) :
    ∃ wires gates tokens : ℕ → ℕ, Poly wires ∧ Poly gates ∧ Poly tokens ∧
      ∀ (l : ℕ) [NeZero (U l)] (pubs : Fin (U l) → Pub p)
        (e : Physical.Entry p (W l)) (A : Pass) (i : ℕ)
        (f : Output p (W l) (U l) → Bool) (q : ℕ),
      let d := compileGuard f (C l) (B l) (N l) e A i (output a l pubs)
      d.space ≤ wires l ∧ blockPhysical q (d.blockOps p) ≤ gates l ∧
        (d.tape p).length ≤ tokens l := by
  have ht := a.uniform.polynomial
  obtain ⟨r,t⟩ := charges p a.width_poly hu hc hb ht
  have s := (resources p a.width_poly hu hc hn ht).1.add r
  have h := t.add (Poly.const 1)
  refine ⟨_,_,_,s,h,(((Poly.const 3).mul s).add (Poly.const 6)).mul h,?_⟩
  intro l hu' pubs e A i f q d
  obtain ⟨g,z⟩ := guard_le (n:=N l) (b:=B l) (c:=C l) f e A i _ (output_le a l pubs)
  have old := (device_bounds (u:=U l) (c:=C l) (n:=N l) e none _ (output_le a l pubs)).2
  have sz : d.space ≤ space p (W l) (U l) (C l) (B l) (N l) (a.uniform.time l) := by
    change d.bits ≤ _ at z
    unfold space
    unfold Device.space at old ⊢
    omega
  exact ⟨sz,(d.physical p q).trans (Nat.add_le_add_right g _),
    (d.length_bound p).trans (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ sz) _) (Nat.add_le_add_right g _))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
