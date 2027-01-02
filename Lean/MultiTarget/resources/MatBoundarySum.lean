import MatBoundary

/-! # Matrix action on arbitrary amplitudes
Neither the reflection nor the output relabeling requires a choice
of an orthonormal complement. The sum ranges over live labels. It
may be exponentially large and supplies no local gate count. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open QuantumPuncture SparseDB Assembly
open scoped Classical InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 360000
variable {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
    (e : Layout w B K) (flip : Equiv.Perm K) (U : Unitary I)

/-- A unit-norm input and its flagged output use disjoint coordinates. -/
def pairColumn (i : {i // w i ≤ B}) : State K :=
  EuclideanSpace.single (e.label i.val) 1 +
    permute flip (e.pack (U (EuclideanSpace.single i.val 1)))

theorem buffered_sum (extra : Extended e)
    (clear : ∀ i j, flip (e.label i) ≠ e.label j) (h : Band w U 2) (v : State K) :
    buffered e flip U v =
      (permute flip).symm ((∑ i, inner ℂ (pairColumn e flip U i) v • pairColumn e flip U i) - v) := by
  let L := {i // w i ≤ B}
  let a := fun j : L => EuclideanSpace.single (e.label j.val) (1:ℂ)
  let b := fun j : L => permute flip (e.pack (U (EuclideanSpace.single j.val 1)))
  have live (j : L) : Within w (B+2) (U (EuclideanSpace.single j.val 1)) := by
    refine h.go _ _ ?_
    intro t ht
    have ne : t ≠ j.val := by rintro rfl; exact Nat.not_lt_of_le j.property ht
    simp [ne]
  have cols (i j : L) : inner ℂ (a i + b i) (a j + b j) = if i = j then 2 else 0 := by
    have apart (s t : L) : inner ℂ (a s) (b t) = 0 := pack_apart e flip clear _ _
    rw [inner_add_left,inner_add_right,inner_add_right,apart,inner_eq_zero_symm.mp (apart j i),
      zero_add, add_zero]
    dsimp only [a,b]
    rw [LinearIsometryEquiv.inner_map_map,pack_inner _ extra (live i) (live j),
      LinearIsometryEquiv.inner_map_map]
    by_cases eq : i = j
    · subst j; simp [one_add_one_eq_two]
    · have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h)
      have n : e.label i.val ≠ e.label j.val :=
        fun g => ne (e.faithful _ _ i.property j.property g)
      simp [EuclideanSpace.inner_single_left,eq,ne,n]
  exact congrArg (permute flip).symm (mirror_sum a b cols v)

end
end Frodo.Security.SeedOnly.UniformGate.Physical
