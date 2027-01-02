import DirectPath

/-! A unitary with a specified row on clean input determines the entire
corresponding basis column. This formulation also handles singleton spaces. -/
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

theorem column {K : Type} [Fintype K] (U : Unitary K) (a b : K)
    (row : ∀ s, U s b = s a) (z : K)
    (h : U (EuclideanSpace.single a 1) z ≠ 0) : z = b := by
  let s : State Unit := EuclideanSpace.single () 1
  let t := U (EuclideanSpace.single a 1)
  have eq : ∀ i : Unit, t b = s i := by
    rintro ⟨⟩
    simp [t,row,s]
  have norm : ‖t‖ = ‖s‖ := by simp [s,t]
  by_contra ne
  exact h (no_escape (fun _ : Unit => b) (fun _ _ _ => rfl) s t eq norm z
    (by rintro ⟨_,e⟩; exact ne e.symm))
end
end Frodo.Security.SeedOnly.UniformGate.Direct
