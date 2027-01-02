import UniformBasis

/-! Agreement on live output coordinates suffices for the entire packed
vector. Equality of norms excludes leakage onto any other work wire. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open QuantumPuncture Rewind SparseDB Assembly
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
variable {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {q : ℕ}

theorem pack_eq (l : Layout w (q+2) K) {u : State I} {v : State K}
    (hu : Within w (q+1) u) (hv : ‖v‖^2 = ‖u‖^2)
    (agree : ∀ i, w i ≤ q+1 → v (l.label i) = u i) : v = l.pack u := by
  have h2 : Within w (q+2) u := fun i hi => hu i (by omega)
  have orth : inner ℂ (l.pack u) (v - l.pack u) = 0 := by
    generalize hr : v - l.pack u = r
    rw [l.expand,sum_inner,← hr]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [EuclideanSpace.inner_single_left]
    by_cases hi : w i ≤ q+1
    · simp [agree i hi,l.at_label h2 i (by omega)]
    · simp [hu i (by omega)]
  have eq : inner ℂ v v = inner ℂ (l.pack u) (l.pack u) := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hv.trans (l.norm h2).symm)
    rw [this]
  have z : inner ℂ (v - l.pack u) (v - l.pack u) = 0 := by
    have rev : inner ℂ (v - l.pack u) (l.pack u) = 0 := by
      rw [← inner_conj_symm,orth,map_zero]
    rw [inner_sub_left,orth,sub_zero,inner_sub_right,eq]
    rw [inner_sub_left,sub_eq_zero] at rev
    rw [rev,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp z)

end
end Frodo.Security.SeedOnly.UniformGate.Routed
