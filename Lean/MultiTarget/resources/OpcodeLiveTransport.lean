import OpcodeLiveCore

/-! Transport between actual depth and public history depth. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.OpcodeLive
open Frodo QuantumPuncture Rewind Assembly Physical.HeaderGate MatrixOracle
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K]

theorem padded_action {J : Type} [Fintype J] (e : I → K) (inj : Function.Injective e)
    (U : Unitary I) (V : Unitary K) (ok : Along e U V)
    (x : I) (g : I → J) (f : K → J)
    (agree : ∀ y, V (EuclideanSpace.single (e x) 1) (e y) ≠ 0 → g y = f (e y)) :
    sumState g (U (EuclideanSpace.single x 1)) =
    sumState f (V (EuclideanSpace.single (e x) 1)) := by
  have eq := ok (EuclideanSpace.single x 1) (EuclideanSpace.single (e x) 1)
    (by intro y; simp [inj.eq_iff])
  rw [sum_along e inj U V ok,← Flat.extend_sum]
  unfold sumState
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases zero : U (EuclideanSpace.single x 1) y = 0
  · rw [zero,zero_smul,zero_smul]
  rw [agree y (by rw [eq]; exact zero)]

theorem within_along (e : I → K) (inj : Function.Injective e) (U : Unitary I) (V : Unitary K)
    (ok : Along e U V) (x : I) (w : K → ℕ) (b : ℕ)
    (live : ∀ y, U (EuclideanSpace.single x 1) y ≠ 0 → w (e y) ≤ b) :
    SparseDB.Within w b (V (EuclideanSpace.single (e x) 1)) := by
  have eq := ok (EuclideanSpace.single x 1) (EuclideanSpace.single (e x) 1)
    (by intro y; simp [inj.eq_iff])
  intro z high
  by_cases hit : ∃ i, e i = z
  · obtain ⟨i,rfl⟩ := hit
    rw [eq]
    by_contra nz
    exact Nat.not_le_of_lt high (live i nz)
  exact no_escape e inj _ _ eq (by simp) z hit

theorem cell_column (w : I → ℕ) (b : ℕ) (f : I → K) (U : Unitary I) (V : Unitary K)
    (x : I) (faith : ∀ i j, w i ≤ b+2 → w j ≤ b+2 → f i = f j → i = j)
    (live : SparseDB.Within w (b+1) (U (EuclideanSpace.single x 1)))
    (cell : ∀ y, w y ≤ b+1 →
      V (Loader.vector (f x)) (f y) = U (EuclideanSpace.single x 1) y) :
    V (Loader.vector (f x)) = sumState f (U (EuclideanSpace.single x 1)) := by
  let m : Layout w (b+2) K := ⟨f,faith⟩
  have n : ‖V (Loader.vector (f x))‖ ^ 2 = ‖U (EuclideanSpace.single x 1)‖ ^ 2 := by
    simp [Loader.vector]
  have done := Routed.pack_eq m live n cell
  rw [expansion] at done
  exact done

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.OpcodeLive
