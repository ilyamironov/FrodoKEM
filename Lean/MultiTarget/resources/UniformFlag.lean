import MonitorSteps
import Polynomial

/-! One-hot first-hit labels. Positive and negative controls are both allowed.
The finite gate set consists of CNOT, Toffoli and diagonal sign gates.
No test depends on an arbitrary subset of basis states. -/
namespace Frodo.Security.SeedOnly.UniformGate
open QuantumPuncture QuantumPuncture.Rewind Simulation
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {J K : Type} [Fintype K] [Fintype J] {w : ℕ}

open private Flag.write Flag.write_apply from SecurityProofs.Quantum.RewindFlag
open private Rewind.phase_apply from SecurityProofs.Quantum.Rewind

/-- One upper bound on the physical width and on the cost per local operation. -/
def flagRate (t w : ℕ) := 2*t + 6*w + 9

theorem flagRate_poly {t w : ℕ → ℕ} (ht : Poly t) (hw : Poly w) :
    Poly (fun n => flagRate (t n) (w n)) :=
  (((Poly.const 2).mul ht).add ((Poly.const 6).mul hw)).add (Poly.const 9)

def signal (x : Fin w → Bool) : Option (Fin w) → Bool
  | none => false
  | some i => x i

def event (enc : K ↪ (Fin w → Bool)) (b : Option (Fin w)) : Finset K :=
  Finset.univ.filter fun i => signal (enc i) b

theorem mem_event (enc : K ↪ (Fin w → Bool)) (b : Option (Fin w)) (i : K) :
    i ∈ event enc b ↔ signal (enc i) b = true := by simp [event]

@[simp] theorem event_none (enc : K ↪ (Fin w → Bool)) :
    event enc none = ∅ := by ext; simp [mem_event,signal]

def hot (a : Option J) : Option J → Bool := fun i => decide (i = a)

theorem hot_injective : Function.Injective (hot (J:=J)) := by
  intro a b h
  simpa [hot] using (congrFun h a).symm

/-- Physical storage consists of a one-hot flag, a work word and a ladder. -/
abbrev Bank (w : ℕ) (J : Type) := (Option J → Bool) × (Fin w → Bool) × (Fin w → Bool)

def placed (enc : K ↪ (Fin w → Bool)) : Flag.Joint J K ↪ Bank w J where
  toFun a := (hot a.1, enc a.2, fun _ => false)
  inj' := by
    intro a b h
    exact Prod.ext (hot_injective (congrArg Prod.fst h)) (enc.injective (congrArg Prod.fst (congrArg Prod.snd h)))

theorem allocation (t w : ℕ) :
    Fintype.card (Option (Fin (2*t+1))) + Fintype.card (Fin w) + Fintype.card (Fin w) =
      2*t+2+2*w ∧ 2*t+2+2*w ≤ flagRate t w := by
  simp only [Fintype.card_option,Fintype.card_fin,flagRate]
  omega

end
end Frodo.Security.SeedOnly.UniformGate
