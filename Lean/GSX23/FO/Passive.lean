import FO.Circuit
import FO.Read

/-! Passive circuits have two oracle instructions and no decapsulation instruction. -/
noncomputable section
open scoped Classical
namespace FO
variable {M R K W I : Type}
abbrev Big (M R W : Type) := R × (DB M R × W)
def inject0 (r0 : R) (u : Vec I) : Vec (R × I) := fun z => if z.1 = r0 then u z.2 else 0
def onI (A : Vec I → Vec I) (u : Vec (R × I)) : Vec (R × I) := fun z =>
  A (fun i => u (z.1,i)) z.2

lemma onI_iso [Fintype R] [Fintype I] {A : Vec I → Vec I} (h : Iso A) :
    Iso (onI (R:=R) A) := by
  constructor
  · intro u v
    funext ⟨r,i⟩
    exact congrFun (h.1 (fun j => u (r,j)) (fun j => v (r,j))) i
  · intro u
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => h.2 (fun i => u (r,i))

lemma onI_inject [Fintype I] (r0 : R) {A : Vec I → Vec I} (h : Iso A) (u : Vec I) :
    onI A (inject0 r0 u) = inject0 r0 (A u) := by
  have hz : A 0 = 0 := by simpa using h.1 0 0
  funext ⟨r,i⟩
  by_cases hr : r = r0
  · simp [onI, inject0, hr]
  · simp only [onI, inject0, ite_eq_right hr]
    exact congrFun hz i

inductive Passive (M R K I : Type) [Fintype I] where
  | localOp (A : Vec I → Vec I) (h : Iso A)
  | coins (a : Probe M R I)
  | hash (a : Probe M K I)

variable [Fintype I]
def Passive.isG : Passive M R K I → Bool
  | .coins _ => true
  | _ => false
def Passive.isH : Passive M R K I → Bool
  | .hash _ => true
  | _ => false

def passiveGate (g : M → R) (H : M → K) : Passive M R K I → Vec I → Vec I
  | .localOp A _ => A
  | .coins a => readW a g
  | .hash a => readW a H

end FO
