import RouteFixed
import RoutePrintPoint

/-! The counter in each finite printer is specialized to the chosen index.
This gives one schedule at each index. It does not interchange the two
quantifiers over schedules and sizes. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    {caps : ℕ → ℕ} (sz : Sizes users caps) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]


def atSize (sz : Sizes users caps) (n : ℕ) [NeZero (users n)] [NeZero (caps n)] : MatrixOracle.Schedule p users caps (fun _ => wires a n (caps n)) :=
  let g := Point.print sz n (stream a n (caps n))
  ⟨true,g.1,g.2.withClock.1,Physical.Printer.fixed (List.replicate (wires a n (caps n)) true) _,
    g.2.withClock.2⟩

theorem emitted (z : Packet p (users n) (caps n)) :
    (atSize a sz n).words n z = stream a n (caps n) z :=
  Point.at_index sz n _ z

theorem built (A : Oracle p) :
    (atSize a sz n).build n A = parsed a n (caps n) A := by
  funext z
  rw [MatrixOracle.Schedule.build_eq, emitted]
  rfl

theorem corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Corresponds a (atSize a sz n) base n := by
  unfold MatrixOracle.Corresponds MatrixOracle.Monitor.Corresponds
  intro x
  rw [built]
  exact refines a n (caps n) _

theorem generated (z : Packet p (users n) (caps n)) :
    (atSize a sz n).uniform.machine.emits n (MatrixOracle.serial true z)
      (unaryValue (atSize a sz n).boundGen n) (stream a n (caps n) z) := by
  rw [unaryValue_eq,← emitted a sz n]
  exact (atSize a sz n).uniform.generates _ _

theorem both {X : Type} (base : X → Ietf.Primitives) (x : X)
    (T : Table p) (z : Shared.Input p (users n) (caps n)) (mode : Public.Mode) :
    setupTest a caps n (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
    (fullMachine ((atSize a sz n).fromMachine (probes a n) n (ofBase p (base x))) z).output T mode := by
  rw [MatrixOracle.Schedule.fromMachine_eq]
  exact MatrixOracle.Corresponds.at_input a _ (fun _ : Unit => base x) n
    (corresponds a sz n (fun _ : Unit => base x)) () T z mode

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
