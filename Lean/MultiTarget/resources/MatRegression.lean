import MatEnd
import MatSchedule
import PhysWitnessFinal

/-! Regression against the two primitive implementations used to prove
the obstruction for a schedule with no matrix input. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open Source PrivateCoins Assembly RewindAmplify QuantumChallengeCell

open Physical.Example
variable (p : Profile)

theorem cache_separates :
    ofBase p (base true) (pub p).seedA ≠ ofBase p (base false) (pub p).seedA := by
  intro eq
  apply different p (msg p) (seed p)
  unfold ct
  rw [← encrypt_ofBase,← encrypt_ofBase,eq]

variable [LinearOrder (Derive p)] (n : ℕ)

def measured (b : Bool) :=
  let v := Witness.material p
  let aux := Physical.Example.coins p
  measureScript ((Wire.splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)) (v (0,0)).2.1
    (monitor (Witness.source p) n 1 (ofBase p (base b))
      ⟨fun _ => pub p,fun _ => fb p,fun _ => salt p,aux.2.2,fun _ => ct p,fun _ => msg p⟩)

theorem measured_eq (b : Bool) :
    measured p n b = UniformGate.decision (base b) ((Witness.source p).strategy n) 1
      (Witness.material p) (fun _ => salt p) (Physical.Example.coins p) (fun _ => ct p) :=
  (monitor_refines (Witness.source p) n 1 (base b)).forward_eq (Witness.material p)
    (fun _ => salt p) (Physical.Example.coins p) (fun _ => ct p) (fun _ => msg p)

theorem measured_lt : measured p n true < measured p n false := by
  rw [measured_eq,measured_eq]
  exact Witness.separation p n

theorem must_read {width : ℕ → ℕ}
    (a : Schedule p (fun _ => 1) (fun _ => 1) width)
    (ok : Corresponds (Witness.source p) a base n) : a.readCache = true := by
  by_contra no
  have eq : a.build n (ofBase p (base true)) = a.build n (ofBase p (base false)) := by
    funext z
    simp only [Schedule.build, Schedule.prepare, ite_eq_right no]
  have hi := (ok true).forward_eq (Witness.material p) (fun _ => salt p)
    (Physical.Example.coins p) (fun _ => ct p) (fun _ => msg p)
  rw [eq] at hi
  exact (Witness.separation p n).ne (hi.symm.trans ((ok false).forward_eq
    (Witness.material p) (fun _ => salt p) (Physical.Example.coins p) (fun _ => ct p) (fun _ => msg p)))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
