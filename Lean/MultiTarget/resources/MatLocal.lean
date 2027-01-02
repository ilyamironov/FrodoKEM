import UniformBasis

/-! Local control blocks before sharing a script across oracle completions. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
open QuantumPuncture QuantumPuncture.Rewind Assembly RewindAmplify
variable {I J M K : Type} [Fintype I] [Fintype K] {wt : I → ℕ} {B q : ℕ}

structure OpCell (K : Type) [Fintype K] where
  before : Unitary K
  test : Unitary K
  ready : Finset K
  oracle : Unitary K

structure LocalPlan (K : Type) [Fintype K] (q : ℕ) where
  boot : Unitary K
  cells : Fin q → OpCell K
  decide : Unitary K
  event : Finset K

def Lines (e : Layout wt B K) (m : J → M) (x : Probe I J M) (y : OpCell K) :=
  BasisGate e x.prepare y.before ∧ BasisGate e x.reference y.oracle ∧
  BasisTest e (x.layer m).marked y.test y.ready

structure LocalParts (e : Layout wt B K) (m : J → M) (P : Public.Plan I J M)
    (k : K) (L : LocalPlan K q) : Prop where
  start : prepared L.boot k = e.pack P.input
  probes : List.Forall₂ (Lines e m) P.probes (List.ofFn L.cells)
  decision : BasisTest e P.event L.decide L.event
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
