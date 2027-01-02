import DirectEventBank

/-! A concrete numbering of disjoint inputs, outputs and scratch wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {I O J A B H : Type} {n : ℕ}
structure Wiring (I O A : Type) (n : ℕ) where
  src : I ↪ Fin n
  dst : O ↪ Fin n
  tmp : A ↪ Fin n
  apart : ∀ j i, src i ≠ dst j
  away : ∀ i j, src i ≠ tmp j
  far : ∀ i j, dst i ≠ tmp j


namespace Wiring

def fromEquiv (e : I ⊕ O ⊕ A ≃ Fin n) : Wiring I O A n where
  src := ⟨fun i => e (.inl i),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  dst := ⟨fun j => e (.inr (.inl j)),fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))⟩
  tmp := ⟨fun k => e (.inr (.inr k)),fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h))⟩
  apart := by intro j i; exact e.injective.ne (by simp)
  away := by intro i k; exact e.injective.ne (by simp)
  far := by intro j k; exact e.injective.ne (by simp)

variable (I O A : Type) [Fintype I] [Fintype O] [Fintype A]

def standard : Wiring I O A (Fintype.card I + (Fintype.card O + Fintype.card A)) :=
  fromEquiv ((Fintype.equivFin (I ⊕ O ⊕ A)).trans (finCongr (by rw [Fintype.card_sum,
    Fintype.card_sum])))

end Wiring

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
