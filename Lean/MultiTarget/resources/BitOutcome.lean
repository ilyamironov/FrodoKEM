import BitEnd

/-! Observable conclusions of the bit-length theorems. The same finite
machine that produces the compiled output pays the resource bill. -/
namespace Frodo.Security.SeedOnly.UniformGate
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

namespace MatrixOracle.BitContract
variable {users caps work wires : ℕ → ℕ} (s : Sizes users caps)
  (a : Source.Family p users work) (b : Schedule p users caps wires)
  {X : Type} (base : X → Ietf.Primitives) (cs : List ℕ)
  [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]

theorem output_limits (ok : Certified s a b base cs) (i : ℕ) (x : X)
    (T : Table p) (v : Shared.Input p (users i) (caps i)) (mode : Public.Mode) :
    let budget := ceiling (caps:=caps) a cs i
    setupTest a caps i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (b.fromMachine (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l, Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (b.bound i l)),
      setupTime s a i + b.runTime (probes a i) i l j A z ≤ budget.time ∧
      setupSpace s a i + b.allocated i (probes a i) l ≤ budget.space := by
  obtain ⟨meaning,cost⟩ := certified s a b base cs ok i
  refine ⟨?_,cost⟩
  rw [Schedule.fromMachine_eq]
  exact Corresponds.at_input a b (fun _ : Unit => base x) i (fun _ => meaning x) () T v mode

end MatrixOracle.BitContract

namespace BitSparse
variable (cx : Address (Derive p) (addressWidth p))
  {users work caps scratch : ℕ → ℕ} (a : Source.Family p users work)
  (out : Output p users caps work scratch a)
  [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
  (printer : Printer a (blocks a out)) (sizes : Sizes users caps)
  {X : Type} (base : X → Ietf.Primitives) (cs : List ℕ)


theorem output_limits (checks : ∀ i, CorrectAt cx a out i)
    (costs : ∀ i, BitContract.Machines sizes a (schedule a (blocks a out) printer) cs i)
    (i : ℕ) (x : X) (T : Table p) (v : Shared.Input p (users i) (caps i)) (mode : Public.Mode) :
    let target := schedule a (blocks a out) printer
    let budget := BitContract.ceiling (caps:=caps) a (BitBudget.overhead cs) i
    setupTest a caps i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (target.fromMachine (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l, BitContract.Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (target.bound i l)),
      setupTime sizes a i + target.runTime (probes a i) i l j A z ≤ budget.time ∧
      setupSpace sizes a i + target.allocated i (probes a i) l ≤ budget.space :=
  BitContract.output_limits sizes a _ base _ (certify cx a out printer sizes base cs checks costs)
    i x T v mode

end BitSparse
end
end Frodo.Security.SeedOnly.UniformGate
