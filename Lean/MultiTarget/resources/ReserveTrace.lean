import FreePrice

/-! Keep the order of oracle touches. True denotes a private lookup,
false denotes a shared lookup, and inversion reverses the word. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

def traceC : Shared.Circuit p I → List Bool
  | .fixed _ => []
  | @Shared.Circuit.lookup _ _ _ _ _ _ _ _ => [false]
  | .seq a b => traceC a ++ traceC b
  | .inverse a => (traceC a).reverse

def traceP : Program p I → List Bool
  | .block a => traceC a
  | @Program.lookup _ _ _ _ _ _ _ _ => [true]
  | .seq a b => traceP a ++ traceP b
  | .inverse a => (traceP a).reverse

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
