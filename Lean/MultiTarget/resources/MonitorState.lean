import MonitorPass

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
/-- Expansion on the basis of the register with the instruction loaded.
The vector on the right of the body contract is independent of its code. -/
def sumState {I K : Type} [Fintype I] [Fintype K] (label : I → K) (v : State I) : State K :=
  ∑ x, v x • EuclideanSpace.single (label x) (1:ℂ)

theorem expansion {I K : Type} [Fintype I] [Fintype K] {wt : I → ℕ} {n : ℕ}
    (e : Layout wt n K) (v : State I) : e.pack v = sumState e.label v := by
  ext i
  simp [Layout.pack,sumState,eq_comm,Pi.single_apply]

theorem packed_single {I K : Type} [Fintype I] [Fintype K] {wt : I → ℕ} {n : ℕ}
    (e : Layout wt n K) (i : I) :
    e.pack (EuclideanSpace.single i 1) = EuclideanSpace.single (e.label i) 1 := by
  rw [expansion,sumState,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
