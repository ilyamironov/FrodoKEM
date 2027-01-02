import WideLayout
import WideAtom

/-! The private and shared parts of a literal are read on the low wires.
The two transposition endpoints use the same blank physical header. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

def testGate (v : Header p) (i : Fin n) :=
  Physical.HeaderGate.physical (get (scratch p) (entry p v) i)

def swapGate (v w : Header p) (i : Fin n) :=
  Physical.HeaderGate.physical (move (scratch p) (entry p v) (entry p w) i)

variable (h : Tape p) (T : Table p)
theorem compare_ok (v : Header p) (i : Fin n) :
    Along store (Local.read v i).run (gate h T (block (testGate v i))) := by
  intro s t eq x
  rw [testGate,physical_eval]
  exact Literal.read_amplitude (entry p) (scratch p) (zeros p) (fun _ => rfl) v i s t eq x

theorem exchange_ok (v w : Header p) (i : Fin n) :
    Along store (Local.swap v w i).run (gate h T (block (swapGate v w i))) := by
  intro s t eq x
  rw [swapGate,physical_eval]
  exact Literal.swap_amplitude (entry p) (scratch p) (zeros p) (fun _ => rfl) v w i s t eq x

end
end Frodo.Security.SeedOnly.UniformGate.Wide
