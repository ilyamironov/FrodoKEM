import MatHeaderProgram
import MatHeaderExtension
import MatHeaderScan

/-! Test a finite event on the entire physical register. Each included
basis value contributes one comparison. This incurs a cost proportional
to the cardinality of the event, which may be exponential. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open Physical

open HeaderGate

def detector (E : Finset (Register p n)) : List (Op p (n+1+(n+3))) :=
  physical (scan E.toList)

theorem detector_bound (E : Finset (Register p n)) :
    (detector E).length ≤ (4*n+3)*E.card := by
  simpa [detector,physical] using scan_bound E.toList

theorem record_zero (x : Register p n) : record x false = extend x := by
  simp only [record,pack,packed,merge_eq,extend,Suffix.append]

theorem record_flag (x : Register p n) (b : Bool) :
    (record x b).2 (flag n) = b :=
  work_val x.2 (fun _ : Fin 1 => b) (fun _ : Fin (n+3) => false) 0

theorem amplitude (h : Tape p) (T : Table p)
    (E : Finset (Register p n)) (x : Register p n) :
    gate h T (block (detector E)) (EuclideanSpace.single (extend x) 1)
      (record x (decide (x ∈ E))) = 1 := by
  have run := scan_run E.toList E.nodup_toList x false
  simp only [Finset.mem_toList,Bool.false_xor] at run
  rw [detector,physical_eval,run.pull]
  erw [record_zero x]
  simp

theorem correct (h : Tape p) (T : Table p)
    (E : Finset (Register p n)) (x : Register p n) (y : Register p (n+1+(n+3)))
    (hy : gate h T (block (detector E)) (EuclideanSpace.single (extend x) 1) y ≠ 0) :
    y ∈ probeBit p (flag n) ↔ x ∈ E := by
  let j := record x (decide (x ∈ E))
  have eq : y = j := by
    by_contra ne
    apply hy
    apply no_escape (fun _ : Unit => j) (fun _ _ _ => Subsingleton.elim _ _)
      (EuclideanSpace.single () 1)
    · intro a
      cases a
      exact (amplitude h T E x).trans (by simp)
    · simp
    · exact fun ⟨_,e⟩ => ne e.symm
  rw [eq,probeBit_mem]
  unfold j
  rw [record_flag,decide_eq_true_iff]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
