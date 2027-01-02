import StructControlLayout
import StructControlRouted

/-! Primitive bounds for the local component of every generated layer.
Work counts ordinary gates after charging for header operations. Space
counts the register plus maximum reusable primitive scratch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}

open Source Source.Adaptive Source.Adaptive.Compact
open Physical.HeaderGate


theorem cost_le (a : ℕ) (l : List (Local H n)) :
    cost a l ≤ l.length * localRate a := by
  induction l with
  | nil => simp [cost]
  | cons g l ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (g.price a).1 ih

def peak (a : ℕ) (l : List (Local H n)) :=
  l.foldr (fun g m => max (g.scratch a) m) 0

theorem peak_le (a : ℕ) (l : List (Local H n)) : peak a l ≤ a+1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons g l ih => exact max_le (g.price a).2.1 ih

def space (l : List (Local (Header p) n)) := portWidth p + n + peak (portWidth p) l

def workspace (p : Profile) (w k : ℕ) :=
  portWidth p + (Translate.width p w+k+10) + (portWidth p+1)

def budget (p : Profile) (w k : ℕ) :=
  (3*(Translate.width p w+k+9)+6)*(limit p w+1) + (limit p w * localRate (portWidth p)+1)

variable (d : Bank p w u k)
def charge (q : ℕ) (op : Opcode p) :=
  (tokens (routed d op)).length + blockPhysical q ((routed d op).map Op.localGate)

theorem space_le (op : Opcode p) :
    space (routed d op) ≤ workspace p w k := Nat.add_le_add_left (peak_le _ _) _

theorem primitive_le (q : ℕ) (op : Opcode p) :
    blockPhysical q ((routed d op).map Op.localGate) ≤ limit p w * localRate (portWidth p)+1 := by
  rw [physical_eq]
  exact Nat.add_le_add_right ((cost_le _ _).trans (Nat.mul_le_mul_right _ (len_routed d op))) _

theorem charge_le (q : ℕ) (op : Opcode p) : charge d q op ≤ budget p w k :=
  Nat.add_le_add ((tokens_le _).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (len_routed d op) _))) (primitive_le d q op)

def totalCharge (q : ℕ) (ls : List (Layer p w u)) :=
  (ls.map fun l => charge d q l.action).sum

theorem total_le (q : ℕ) (ls : List (Layer p w u)) :
    totalCharge d q ls ≤ ls.length * budget p w k := by
  induction ls with
  | nil => simp [totalCharge]
  | cons l ls ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (charge_le d q l.action) ih

section Families
variable (p : Profile) {work users extra : ℕ → ℕ}

theorem step_poly {f : ℕ → ℕ} (hw : Poly work) (hf : Poly f) :
    Poly fun i => stepCost (work i) (f i) :=
  (hw.add (Poly.const 1)).mul (((Poly.const 15).mul hf).add (Poly.const 2))

theorem limit_poly (hw : Poly work) : Poly fun i => limit p (work i) := by
  have t := step_poly hw (step_poly hw (step_poly hw (Poly.const (17*Translate.spill p+15))))
  exact ((Poly.const 15).mul (((Poly.const 15).mul t).add (Poly.const 2))).add (Poly.const 2)

theorem resources (hw : Poly work) (hu : Poly users) (hs : Poly extra) :
    (Poly fun i => workspace p (work i) (bankWidth p (work i) (users i) (extra i))) ∧
    (Poly fun i => budget p (work i) (bankWidth p (work i) (users i) (extra i))) := by
  have base := ((Poly.const (Translate.spill p)).add (hw.add (Poly.const 1))).add (bank_poly p hw hu hs)
  have lim := limit_poly p hw
  refine ⟨((Poly.const (portWidth p)).add (base.add (Poly.const 10))).add (Poly.const (portWidth p+1)),?_⟩
  exact ((((Poly.const 3).mul (base.add (Poly.const 9))).add (Poly.const 6)).mul
    (lim.add (Poly.const 1))).add ((lim.mul (Poly.const (localRate (portWidth p)))).add (Poly.const 1))

variable {p} (a : Family p users work) [∀ i, NeZero (users i)]

theorem generated_resources (hu : Poly users) (hs : Poly extra) (q : ℕ → ℕ)
    (pubs : ∀ i, Fin (users i) → Pub p) :
    (Poly fun i => workspace p (work i) (bankWidth p (work i) (users i) (extra i))) ∧
    (Poly fun i => totalCharge (standard p (work i) (users i) (extra i)) (q i)
      (layers a i (pubs i))) := by
  obtain ⟨s,t⟩ := resources p a.width_poly hu hs
  refine ⟨s,(a.uniform.polynomial.mul t).of_le ?_⟩
  intro i
  exact (total_le _ _ _).trans (Nat.mul_le_mul_right _ (generated_size a i (pubs i)).1)

end Families
end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
