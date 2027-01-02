import PackedShadowCost
import BitContract

/-! Values for a single transform probe with one user and one challenge.
The tariff parameter 2 is the number of private calls in this standalone
block. Enclosing schedules may require a larger tariff. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix
open PackedDetector (A anyOf anyOf_eval anyOf_nodes)
open BitRecord.Reply.Digest (bank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

def standard (l : KEM.Level) (g : KEM.Generator) : Profile := ⟨l,.standard,g⟩

def figures (p : Profile) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (p.secBytes*8,A p,portWidth p,lengthBound p 1 1,gateBound p 1 1 2)

theorem frodo640 (g : KEM.Generator) :
    figures (standard .l640 g) = (128,78273,407619,3760427,46037212669967992) := by
  unfold figures gateBound portWidth
  rw [BitContract.row_length]
  cases g <;> decide

theorem frodo976 (g : KEM.Generator) :
    figures (standard .l976 g) = (192,126721,628419,6087531,195352129526146104) := by
  unfold figures gateBound portWidth
  rw [BitContract.row_length]
  cases g <;> decide

theorem frodo1344 (g : KEM.Generator) :
    figures (standard .l1344 g) = (256,174081,864515,8362411,506437881158368504) := by
  unfold figures gateBound portWidth
  rw [BitContract.row_length]
  cases g <;> decide

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
