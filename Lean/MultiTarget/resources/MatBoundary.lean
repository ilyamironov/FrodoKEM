import UniformBasis
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Unitary extension through the sparse boundary

The reference unitary may increase occupancy on an input already at the
bound. Its outgoing columns still fit in the two spare slots. To extend the
encoded columns simultaneously, move the outgoing columns to the other
value of a spare bit. Reflect in the span of each incoming column plus
its flagged output, then undo the flag permutation.

This is a finite-dimensional unitary formula. It supplies no decomposition
of the reflection into the local gate alphabet.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open QuantumPuncture SparseDB Assembly
open scoped Classical InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}

section
variable {α : Type} (a b : α → State K)

def mirror : Unitary K := (Submodule.span ℂ (Set.range fun i => a i + b i)).reflection

theorem mirror_apply
    (same : ∀ i j, inner ℂ (a i) (a j) = inner ℂ (b i) (b j))
    (apart : ∀ i j, inner ℂ (a i) (b j) = 0) (i : α) :
    mirror a b (a i) = b i := by
  let S := Submodule.span ℂ (Set.range fun i => a i + b i)
  have plus : a i + b i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have minus : a i - b i ∈ Sᗮ := by
    have hs : S ≤ (Submodule.span ℂ {a i - b i})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_left, inner_add_right, inner_add_right, same,
        apart, inner_eq_zero_symm.mp (apart j i), add_zero, zero_add, sub_self]
    exact (S.mem_orthogonal' _).mpr (fun x hx =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hx))
  have p := Submodule.reflection_mem_subspace_eq_self plus
  have m := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg minus
  change S.reflection (a i) = b i
  apply smul_right_injective (State K) (by simp : (2:ℂ) ≠ 0)
  dsimp only
  rw [two_smul,two_smul]
  have eq : S.reflection (a i + b i) + S.reflection (a i - b i) = b i + b i := by
    rw [p,m]
    abel
  rw [← map_add, show a i + b i + (a i - b i) = a i + a i by abel, map_add] at eq
  exact eq

/-- Every vector in the reflected family has squared norm two.
The coefficient two in the reflection cancels this normalization, so
the action uses only inner products, scalar multiplication and sums. -/
theorem mirror_sum [Fintype α] [DecidableEq α]
    (columns : ∀ i j, inner ℂ (a i + b i) (a j + b j) = if i = j then 2 else 0)
    (v : State K) :
    mirror a b v = (∑ i, (inner ℂ (a i + b i) v) • (a i + b i)) - v := by
  let z := fun i => a i + b i
  let S := Submodule.span ℂ (Set.range z)
  let u := ∑ i, inner ℂ (z i) v • z i
  have plus : u ∈ S := by
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have minus : v + v - u ∈ Sᗮ := by
    have hs : S ≤ (Submodule.span ℂ {v + v - u})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
        inner_add_right]
      unfold u
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right]
        have hj : inner ℂ (z j) (z j) = 2 := (columns j j).trans (ite_eq_left rfl)
        rw [hj,mul_two,sub_self]
      · intro i _ ne
        have hi : inner ℂ (z j) (z i) = 0 := (columns j i).trans (ite_eq_right (Ne.symm ne))
        rw [inner_smul_right,hi,mul_zero]
      · simp
    exact (S.mem_orthogonal _).mpr fun x hx =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hx)
  change S.reflection v = u - v
  have eq : S.reflection u + S.reflection (v + v - u) = u - v + (u - v) := by
    rw [Submodule.reflection_mem_subspace_eq_self plus,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg minus]
    abel
  rw [← map_add, show u + (v + v - u) = v + v by abel, map_add] at eq
  apply smul_right_injective (State K) (by simp : (2:ℂ) ≠ 0)
  simpa only [two_smul] using eq
end

def permute (flip : Equiv.Perm K) : Unitary K :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ flip

variable (e : Layout w B K)

theorem pack_apart (flip : Equiv.Perm K) (clear : ∀ i j, flip (e.label i) ≠ e.label j)
    (v : State I) (i : I) :
    inner ℂ (EuclideanSpace.single (e.label i) 1) (permute flip (e.pack v)) = 0 := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change (∑ j, if e.label j = flip.symm (e.label i) then v j else 0) = 0
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right fun h => clear j i (flip.eq_symm_apply.mp h)

def Extended (e : Layout w B K) : Prop :=
  ∀ i j, w i ≤ B+2 → w j ≤ B+2 → e.label i = e.label j → i = j

theorem pack_inner (extra : Extended e) {v u : State I}
    (hv : Within w (B+2) v) (hu : Within w (B+2) u) :
    inner ℂ (e.pack v) (e.pack u) = inner ℂ v u := by
  let f : Layout w (B+2) K := ⟨e.label,extra⟩
  change inner ℂ (f.pack v) (f.pack u) = _
  rw [f.expand,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_single_left]
  by_cases h : w i ≤ B+2
  · rw [f.at_label hu i h]
    simp [mul_comm]
  · rw [hv i (lt_of_not_ge h)]
    simp

def buffered (flip : Equiv.Perm K) (U : Unitary I) : Unitary K :=
  (mirror (fun i : {i // w i ≤ B} => EuclideanSpace.single (e.label i.val) 1)
    (fun i => permute flip (e.pack (U (EuclideanSpace.single i.val 1))))).trans
    (permute flip).symm

theorem buffered_gate (extra : Extended e) (flip : Equiv.Perm K)
    (clear : ∀ i j, flip (e.label i) ≠ e.label j) (U : Unitary I) (h : Band w U 2) :
    BasisGate e U (buffered e flip U) := by
  intro i hi
  let L := {i // w i ≤ B}
  let a := fun j : L => EuclideanSpace.single (e.label j.val) (1:ℂ)
  let b := fun j : L => permute flip (e.pack (U (EuclideanSpace.single j.val 1)))
  have live (j : L) : Within w (B+2) (U (EuclideanSpace.single j.val 1)) := by
    refine h.go _ _ ?_
    intro t ht
    have ne : t ≠ j.val := by rintro rfl; exact Nat.not_lt_of_le j.property ht
    simp [ne]
  have same (j k : L) : inner ℂ (a j) (a k) = inner ℂ (b j) (b k) := by
    dsimp only [a,b]
    rw [LinearIsometryEquiv.inner_map_map,pack_inner _ extra (live j) (live k),
      LinearIsometryEquiv.inner_map_map]
    by_cases eq : j.val = k.val
    · simp [eq]
    · have q : e.label j.val ≠ e.label k.val :=
        fun g => eq (e.faithful _ _ j.property k.property g)
      simp [EuclideanSpace.inner_single_left, eq, q]
  have apart (j k : L) : inner ℂ (a j) (b k) = 0 := pack_apart e flip clear _ _
  exact (congrArg (permute flip).symm (mirror_apply a b same apart ⟨i,hi⟩)).trans
    ((permute flip).symm_apply_apply _)

end
end Frodo.Security.SeedOnly.UniformGate.Physical
