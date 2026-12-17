import Model

/-! Output of reversible compilation. One extra retained register per measured branch.
    The secret controls affect only the changed gates. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control
open scoped Classical
noncomputable section

def Space (I Y : Type) : ℕ → Type := Nat.rec (motive := fun _ => Type) I (fun _ A => Y × A)

instance spaceFinite (I Y : Type) [Fintype I] [Fintype Y] (n : ℕ) : Fintype (Space I Y n) :=
  Nat.rec (motive := fun d => Fintype (Space I Y d)) (inferInstanceAs (Fintype I))
    (fun d ih =>
      letI : Fintype (Space I Y d) := ih
      inferInstanceAs (Fintype (Y × Space I Y d))) n

instance spaceNonempty (I Y : Type) [Nonempty I] [Nonempty Y] (n : ℕ) : Nonempty (Space I Y n) :=
  Nat.rec (motive := fun d => Nonempty (Space I Y d)) (inferInstanceAs (Nonempty I))
    (fun d ih =>
      letI : Nonempty (Space I Y d) := ih
      inferInstanceAs (Nonempty (Y × Space I Y d))) n

structure Compiled (A J M H : Type) [Fintype A] (msg : H → J → M) (q k : ℕ) where
  plan : Public.Plan A J M
  run : H → List (Layer A)
  agree : ∀ h, (run h).map referenceOnly = plan.probes.map (Probe.layer (msg h))
  length : plan.probes.length = q
  cost : ∀ p ∈ plan.probes, p.cost ≤ k

def Compiled.score {A J M H : Type} [Fintype A] {msg : H → J → M} {q k : ℕ}
    (c : Compiled A J M H msg q k) (h : H) :=
  QROM.acceptMass c.plan.event (QuantumPuncture.run true (c.run h) c.plan.input)

end
end Frodo.Security.QuantumPuncture.Rewind.Control
