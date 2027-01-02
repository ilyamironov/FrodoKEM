import DirectPath

/-! Encode valid histories directly. All other logical labels use a
disjoint part of the physical space. The encoding is a proof object.
The preparation only writes the active registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

variable {X K I Y : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype K] {d n q k : ℕ}

structure Carrier (X I K : Type) (wt : I → ℕ) (B : ℕ) where
  ref : X ↪ I
  live : X ↪ K
  other : I → K
  disjoint : ∀ x i, live x ≠ other i
  faithful : ∀ i j, wt i ≤ B → wt j ≤ B → other i = other j → i = j

namespace Carrier
variable {wt : I → ℕ} {B : ℕ} (C : Carrier X I K wt B)
def label := Function.extend C.ref C.live C.other

theorem on (x : X) : C.label (C.ref x) = C.live x :=
  C.ref.injective.extend_apply C.live C.other x

theorem off (i : I) (h : ¬ ∃ x, C.ref x = i) : C.label i = C.other i := by
  simp [label,Function.extend,h]

theorem inject (i j : I) (hi : wt i ≤ B) (hj : wt j ≤ B)
    (eq : C.label i = C.label j) : i = j := by
  by_cases a : ∃ x, C.ref x = i
  · obtain ⟨x,rfl⟩ := a
    by_cases b : ∃ y, C.ref y = j
    · obtain ⟨y,rfl⟩ := b
      rw [on,on] at eq
      exact congrArg C.ref (C.live.injective eq)
    · rw [on,off _ _ b] at eq
      exact (C.disjoint _ _ eq).elim
  · rw [off _ _ a] at eq
    by_cases b : ∃ y, C.ref y = j
    · obtain ⟨y,rfl⟩ := b
      rw [on] at eq
      exact (C.disjoint _ _ eq.symm).elim
    · rw [off _ _ b] at eq
      exact C.faithful _ _ hi hj eq

theorem test (P : I → Prop) (Q : K → Prop)
    (active : ∀ x, Q (C.live x) ↔ P (C.ref x))
    (rest : ∀ i, Q (C.other i) ↔ P i) (i : I) : Q (C.label i) ↔ P i := by
  by_cases a : ∃ x, C.ref x = i
  · obtain ⟨x,rfl⟩ := a
    rw [on]; exact active _
  · rw [off _ _ a]; exact rest _

theorem transfer (s : State X) (u : State I) (v : State K)
    (ref_eq : ∀ x, u (C.ref x) = s x) (live_eq : ∀ x, v (C.live x) = s x)
    (hu : ‖u‖ = ‖s‖) (hv : ‖v‖ = ‖s‖) (z : K) :
    v z = ∑ i, if C.label i = z then u i else 0 := by
  have zero := no_escape C.ref C.ref.injective s u ref_eq hu
  by_cases hit : ∃ x, C.live x = z
  · obtain ⟨x,rfl⟩ := hit
    rw [Finset.sum_eq_single (C.ref x),on,ite_eq_left rfl,ref_eq,live_eq]
    · intro i _ ne
      by_cases h : ∃ y, C.ref y = i
      · obtain ⟨y,rfl⟩ := h
        rw [on,ite_eq_right (C.live.injective.ne (fun a => ne (congrArg C.ref a)))]
      · simp [zero i h]
    · simp
  · rw [no_escape C.live C.live.injective s v live_eq hv z hit]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : ∃ y, C.ref y = i
    · obtain ⟨y,rfl⟩ := h
      rw [on,ite_eq_right (fun e => hit ⟨y,e⟩)]
    · simp [zero i h]
end Carrier
end
end Frodo.Security.SeedOnly.UniformGate.Direct
