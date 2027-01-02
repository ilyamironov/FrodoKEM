import BitMachines
import BitSparseBlocks

/-! Interface between local sparse proofs and the full bit-length contract.
This implication leaves the tick compiler, detector and uniform printer as
explicit inputs. No semantic correspondence or whole-run price is assumed. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Simulation PrivateCoins MatrixOracle Routed Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} [LinearOrder (Derive p)]
variable (cx : Address (Derive p) (addressWidth p))
  {users work caps scratch : ℕ → ℕ} (a : Source.Family p users work)
  (out : Output p users caps work scratch a)
  [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
  (printer : Printer a (blocks a out)) (sizes : Sizes users caps)
  {X : Type} (base : X → Ietf.Primitives) (cs : List ℕ)

theorem certify (checks : ∀ i, CorrectAt cx a out i)
    (costs : ∀ i, BitContract.Machines sizes a (schedule a (blocks a out) printer) cs i) :
    BitContract.Certified sizes a (schedule a (blocks a out) printer) base (BitBudget.overhead cs) :=
  ⟨fun i => corresponds cx a out printer base i (checks i),
    fun i => BitContract.of_machines sizes a _ cs i (costs i)⟩

theorem run_limits (checks : ∀ i, CorrectAt cx a out i)
    (costs : ∀ i, BitContract.Machines sizes a (schedule a (blocks a out) printer) cs i)
    (i : ℕ) :
    let target := schedule a (blocks a out) printer
    let budget := BitContract.ceiling (caps:=caps) a (BitBudget.overhead cs) i
    MatrixOracle.Corresponds a target base i ∧ ∀ l, BitContract.Allowed (probes a i) l →
      ∀ A z (j : Fin (2^l)) (_ : Coins p (target.bound i l)),
        setupTime sizes a i + target.runTime (probes a i) i l j A z ≤ budget.time ∧
        setupSpace sizes a i + target.allocated i (probes a i) l ≤ budget.space :=
  BitContract.certified sizes a _ base _ (certify cx a out printer sizes base cs checks costs) i

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse
