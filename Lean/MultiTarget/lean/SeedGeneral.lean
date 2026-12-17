import SeedSwap
import SecurityProofs.Quantum.RewindCombine

/-! Use one database basis for the lifted workspace unitaries and visible measurements. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open scoped Classical
noncomputable section
open Finset
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq
variable {X R Z : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]

theorem compute_size (U : Unitary Z) (v : Ket X R Z) : ‖compute U v‖=‖v‖ := by
  have h := compute_norm U v
  have e : (inferInstance : LinearOrder X).toDecidableEq = Classical.typeDecidableEq X := Subsingleton.elim _ _
  rw [e] at h
  exact h

theorem compute_diff (U : Unitary Z) (v w : Ket X R Z) : ‖compute U v-compute U w‖=‖v-w‖ := by
  have h := compute_dist U v w
  have e : (inferInstance : LinearOrder X).toDecidableEq = Classical.typeDecidableEq X := Subsingleton.elim _ _
  rw [e] at h
  exact h

theorem visible_size (f : Z → Z) (v : Ket X R Z) : ∑ i, ‖Measured.visible f v i‖^2 = ‖v‖^2 := by
  exact part_mass (I := Z × DB X R) (fun p => f p.1) v

theorem visible_diff (f : Z → Z) (v w : Ket X R Z) :
    ∑ i, ‖Measured.visible f v i - Measured.visible f w i‖^2 = ‖v-w‖^2 := by
  exact part_dist (I := Z × DB X R) (fun p => f p.1) v w

end
end Frodo.Security.SeedOnly
