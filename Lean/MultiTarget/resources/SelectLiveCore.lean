import CoherentMove
import MatHeaderAlong

/-! A reversible save within one instruction class. The class is defined by
the reader, so it need not be syntactically independent of the saved record. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
open Frodo QuantumPuncture Rewind QuantumChallengeCell
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000

variable {I Y K O : Type} [Fintype I] [Fintype Y] [Fintype K]

theorem save_twice (wt : I → ℕ) (z : Y) (f : I → Y) (r n : ℕ) :
    Function.Involutive (Coherent.Move.save wt z f r n).pull := by
  intro x
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => exact (Control.recordPerm z f n).symm_apply_apply x
    | succ r => exact Prod.ext rfl (ih r x.2)

/-- If a row only reads columns in its own instruction class, a permutation
row cannot send its index to another class. For a self-inverse permutation
this also determines the full column, including all off-class entries. -/
theorem stable_column (V : Unitary K) (read : K → O) (o : O) (move : K → K)
    (twice : Function.Involutive move)
    (restrict : ∀ x (s t : State K), (∀ y, read y = read x → s y = t y) → V s x = V t x)
    (row : ∀ x, read x = o → ∀ s, V s x = s (move x))
    (x : K) (hit : read x = o) :
    read (move x) = o ∧
    V (EuclideanSpace.single x 1) = EuclideanSpace.single (move x) 1 := by
  have stable : read (move x) = o := by
    by_contra bad
    have eq := restrict x (EuclideanSpace.single (move x) 1) 0 (by
      intro y same
      have ne : y ≠ move x := fun e => bad (e ▸ same.trans hit)
      simp [ne])
    rw [row x hit] at eq
    simp at eq
  refine ⟨stable, ?_⟩
  ext y
  by_cases yes : read y = o
  · rw [row y yes]
    have iff : move y = x ↔ y = move x := by
      constructor
      · intro e
        rw [← e,twice y]
      · intro e
        rw [e,twice x]
    simp [iff]
  · have eq := restrict y (EuclideanSpace.single x 1) 0 (by
      intro r same
      have ne : r ≠ x := fun e => yes (same.symm.trans ((congrArg read e).trans hit))
      simp [ne])
    have ne : y ≠ move x := fun e => yes ((congrArg read e).trans stable)
    rw [eq]
    simp [ne]

/-- The padded target exists at the original height, and restriction gives
the exact column there. No bound on the requested record index is assumed. -/
theorem unpad_column {e : I → K} {U : Unitary I} {V : Unitary K}
    (along : Physical.HeaderGate.Along e U V) (inj : Function.Injective e)
    (x : I) (z : K) (col : V (EuclideanSpace.single (e x) 1) = EuclideanSpace.single z 1) :
    ∃ y, e y = z ∧ U (EuclideanSpace.single x 1) = EuclideanSpace.single y 1 := by
  have eq := along (EuclideanSpace.single x 1) (EuclideanSpace.single (e x) 1)
    (by intro y; simp [inj.eq_iff])
  have has : ∃ y, e y = z := by
    by_contra off
    have outside := Physical.HeaderGate.no_escape e inj _ _ eq (by simp) z off
    rw [col] at outside
    simp at outside
  obtain ⟨y,rfl⟩ := has
  refine ⟨y,rfl,?_⟩
  ext r
  rw [← eq,col]
  simp [inj.eq_iff]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
