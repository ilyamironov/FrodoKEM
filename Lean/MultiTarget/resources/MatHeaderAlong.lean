import SecurityProofs.Quantum.ExtractTransparency

/-! The clean workspace condition is a subspace invariant. Equality of
amplitudes on the image accounts for the whole norm of a clean input. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

open QuantumPuncture
variable {I K : Type} [Fintype I] [Fintype K]

def Along (e : I → K) (U : Unitary I) (V : Unitary K) :=
  ∀ (s : State I) (t : State K), (∀ i, t (e i) = s i) → ∀ i, V t (e i) = U s i

theorem Along.then_gate {e : I → K} {U U' : Unitary I} {V V' : Unitary K}
    (a : Along e U V) (b : Along e U' V') : Along e (U.trans U') (V.trans V') :=
  fun s t eq => b _ _ (a s t eq)

theorem no_escape (e : I → K) (inj : Function.Injective e)
    (s : State I) (t : State K) (eq : ∀ i, t (e i) = s i) (norm : ‖t‖ = ‖s‖)
    (z : K) (off : ¬ ∃ i, e i = z) : t z = 0 := by
  let E := Finset.univ.image e
  have mass : ∑ j ∈ E, ‖t j‖^2 = ‖t‖^2 := by
    rw [norm,PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ),Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl (fun i _ => by rw [eq])
  have extra : ∑ j ∈ insert z E, ‖t j‖^2 ≤ ‖t‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : K => ℂ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_insert (show z ∉ E by simpa [E] using off),mass,add_le_iff_nonpos_left] at extra
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm extra (sq_nonneg _)))

theorem Along.column {e : I → K} {U : Unitary I} {V : Unitary K}
    (a : Along e U V) (inj : Function.Injective e) (i : I) :
    V (EuclideanSpace.single (e i) 1) =
      ∑ j, EuclideanSpace.single (e j) (U (EuclideanSpace.single i 1) j) := by
  have eq := a (EuclideanSpace.single i 1) (EuclideanSpace.single (e i) 1) (by
    intro j; simp [inj.eq_iff])
  ext z
  by_cases hit : ∃ j, e j = z
  · obtain ⟨j,rfl⟩ := hit
    rw [eq]
    simp [Pi.single_apply,inj.eq_iff]
  · rw [no_escape _ inj _ _ eq (by simp) _ hit]
    simp [show ∀ j, z ≠ e j from fun j h => hit ⟨j,h.symm⟩]
end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
