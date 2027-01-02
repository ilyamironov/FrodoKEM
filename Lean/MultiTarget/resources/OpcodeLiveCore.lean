import FlatLiveSource
import StructPack

/-! A reversible adaptive tick can be read column-wise.  The selected
operation is unitary, and the tick has no matrix elements between two
different reader classes.  Agreement on the input class accounts for
the full column, including when the action creates a superposition. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.OpcodeLive
open Frodo QuantumPuncture Rewind Assembly Physical.HeaderGate
open scoped Classical
noncomputable section

variable {I K O : Type} [Fintype I] [Fintype K]

theorem same_column (U V : Unitary I) (read : I → O) (x : I)
    (rows : ∀ y, read y = read x → ∀ v, U v y = V v y)
    (restrict : ∀ y (s t : State I), (∀ z, read z = read y → s z = t z) → U s y = U t y) :
    U (EuclideanSpace.single x 1) = V (EuclideanSpace.single x 1) ∧
    ∀ y, U (EuclideanSpace.single x 1) y ≠ 0 → read y = read x := by
  let w (y : I) : ℕ := if read y = read x then 0 else 2
  let layout : Layout w (0+2) I := ⟨id,fun _ _ _ _ e => e⟩
  have support (y : I) (nz : U (EuclideanSpace.single x 1) y ≠ 0) : read y = read x := by
    by_contra ne
    apply nz
    rw [restrict y _ 0 (fun z h => by
      have diff : z ≠ x := by intro e; exact ne (h.symm.trans (congrArg read e))
      simp [diff]),map_zero]
    rfl
  refine ⟨?_,support⟩
  have within : SparseDB.Within w 1 (U (EuclideanSpace.single x 1)) := by
    intro y high
    by_contra nz
    simp [w,support y nz] at high
  have agree (y : I) (hy : w y ≤ 1) :
      V (EuclideanSpace.single x 1) (layout.label y) = U (EuclideanSpace.single x 1) y := by
    have eq : read y = read x := by by_contra ne; simp [w,ne] at hy
    exact (rows y eq _).symm
  have e := Routed.pack_eq layout within (by simp) agree
  rw [e]
  ext i
  simp [Layout.pack,layout]

theorem sum_along (e : I → K) (inj : Function.Injective e) (U : Unitary I) (V : Unitary K)
    (ok : Along e U V) (x : I) :
    V (EuclideanSpace.single (e x) 1) = sumState e (U (EuclideanSpace.single x 1)) := by
  rw [ok.column inj, sumState]
  refine Finset.sum_congr rfl ?_
  intro y _
  ext z
  simp

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.OpcodeLive
