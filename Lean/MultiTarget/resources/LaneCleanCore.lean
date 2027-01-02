import LowSwitch
import AddressWireSafe
import SelectLinear

/-! Convert a bounded matrix-element contract into a clean, reversible
action on the whole live subspace. A packed column has the full norm of
the source column, leaving no amplitude for dirty ancillas. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {I K : Type} [Fintype I] [Fintype K]
open private SelectScan.on_support from SelectLinear
open private SelectLive.sum_single from SelectLive

structure CleanRun (wt : I → ℕ) (b : ℕ) (f : I → K)
    (U : Unitary I) (V R : Unitary K) : Prop where
  support : ∀ v, SparseDB.Within wt b v → SparseDB.Within wt (b+1) (U v)
  forward : ∀ v, SparseDB.Within wt b v → V (sumState f v) = sumState f (U v)
  outside : ∀ v, SparseDB.Within wt b v → ∀ k, (∀ y, wt y ≤ b+1 → f y ≠ k) →
    V (sumState f v) k = 0
  reverse : ∀ v, SparseDB.Within wt b v → R (sumState f (U v)) = sumState f v

private theorem single_live (wt : I → ℕ) {b : ℕ} {x : I} (hx : wt x ≤ b) :
    SparseDB.Within wt b (EuclideanSpace.single x 1) := by
  intro i hi
  have ne : i ≠ x := fun h => Nat.not_le_of_lt hi (h.symm ▸ hx)
  simp [ne]

theorem clean_of_cells (wt : I → ℕ) (b : ℕ) (f : I → K)
    (U : Unitary I) (V R : Unitary K)
    (faith : ∀ i j, wt i ≤ b+2 → wt j ≤ b+2 → f i = f j → i = j)
    (live : ∀ v, SparseDB.Within wt b v → SparseDB.Within wt (b+1) (U v))
    (cell : ∀ x, wt x ≤ b → ∀ y, wt y ≤ b+1 →
      V (Loader.vector (f x)) (f y) = U (EuclideanSpace.single x 1) y)
    (adjoint : R = V.symm) : CleanRun wt b f U V R := by
  have forward : ∀ v, SparseDB.Within wt b v → V (sumState f v) = sumState f (U v) := by
    intro v hv
    apply SelectScan.on_support
    intro x nz
    have hx : wt x ≤ b := le_of_not_gt (fun hi => nz (hv x hi))
    exact Route.OpcodeLive.cell_column wt b f U V x faith
      (live _ (single_live wt hx)) (cell x hx)
  refine ⟨live,forward,?_,?_⟩
  · intro v hv k miss
    let ev : State K →ₗ[ℂ] ℂ := ⟨⟨fun ψ => ψ k,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    rw [forward v hv]
    change ev (sumState f (U v)) = 0
    rw [sumState,map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    change (U v y • EuclideanSpace.single (f y) (1:ℂ)) k = 0
    by_cases hy : wt y ≤ b+1
    · simp [Ne.symm (miss y hy)]
    · rw [live v hv y (lt_of_not_ge hy),zero_smul]
      rfl
  · intro v hv
    rw [adjoint,← forward v hv,LinearIsometryEquiv.symm_apply_apply]

theorem CleanRun.column {wt : I → ℕ} {b : ℕ} {f : I → K}
    {U : Unitary I} {V R : Unitary K} (ok : CleanRun wt b f U V R)
    (x : I) (hx : wt x ≤ b) :
    V (Loader.vector (f x)) = sumState f (U (EuclideanSpace.single x 1)) ∧
    (∀ k, (∀ y, wt y ≤ b+1 → f y ≠ k) → V (Loader.vector (f x)) k = 0) ∧
    R (sumState f (U (EuclideanSpace.single x 1))) = Loader.vector (f x) := by
  have h := single_live wt hx
  simpa only [SelectLive.sum_single] using
    And.intro (ok.forward _ h) (And.intro (ok.outside _ h) (ok.reverse _ h))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
