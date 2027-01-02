import RouteMarkCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Closed elementary upper bounds. Both routing sweeps and the
compute-copy-uncompute circuit are included. -/

theorem standard640 (u : ℕ) :
    gateCap ⟨.l640,.standard,.shake⟩ u =
      24203431668*u^2 + 4357048004333667895942833540072*u + 234 := by
  have h : pinCount ⟨.l640,.standard,.shake⟩ = 6464581 := by decide
  rw [gateCap,Mark.Examples.standard640]
  unfold routeGates routeBound
  rw [h]
  ring

theorem standard976 (u : ℕ) :
    gateCap ⟨.l976,.standard,.shake⟩ u =
      58948250868*u^2 + 46507793095838627555743651750632*u + 234 := by
  have h : pinCount ⟨.l976,.standard,.shake⟩ = 15744709 := by decide
  rw [gateCap,Mark.Examples.standard976]
  unfold routeGates routeBound
  rw [h]
  ring

theorem standard1344 (u : ℕ) :
    gateCap ⟨.l1344,.standard,.shake⟩ u =
      110799495924*u^2 + 293140029210134379624213928084968*u + 234 := by
  have h : pinCount ⟨.l1344,.standard,.shake⟩ = 29593861 := by decide
  rw [gateCap,Mark.Examples.standard1344]
  unfold routeGates routeBound
  rw [h]
  ring

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
