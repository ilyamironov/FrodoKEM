import RouteBatch
import RouteReadGenerated
import RouteReadTick

/-! The same public layout and finite operations cover the entire generated
source, including adaptive submissions and challenge exhaustion. -/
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
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]


def programs (z : Packet p (users n) cap) :
    Batch p (users n) cap (work n) (a.uniform.time n) := fun h T =>
  let rs := splitTape p h
  let g := rs.1
  let v := z.1
  let t := Wire.emit g (Parallel.compile ((a.strategy n T).play v.keys)) (Hist.empty (limit:=cap))
  let aux : Shared.Coins p (users n) cap := (rs.2.1,rs.2.2,v.pads)
  let enc := MatrixOracle.reencrypt z.2 v.keys g T
  let V := Transport.context (g ∘ v.keys) v.fallback enc TwoMarks.pad v.salt aux v.body
  ⟨Transport.height t,(Physical.scheduled_height (a.scheduled n T v.keys) g _).trans
    (Nat.mul_le_mul_left _ (a.uniform.length n v.keys)),
    (Transport.realize V t []).lower (Classical.arbitrary (Field p))⟩

theorem exact_generated (z : Packet p (users n) cap) : ExactBatch (programs a n cap z) := by
  intro h T b j
  let g := (splitTape p h).1
  let v := z.1
  let aux : Shared.Coins p (users n) cap := ((splitTape p h).2.1,(splitTape p h).2.2,v.pads)
  let enc := MatrixOracle.reencrypt z.2 v.keys g T
  let V := Transport.context (g ∘ v.keys) v.fallback enc TwoMarks.pad v.salt aux v.body
  exact (good_generated a n V v.keys T g).tick_exact (Classical.arbitrary (Field p))
    (Physical.emptyEntry p (work n)) (programs a n cap z h T).height b j

def compile : Compiled (programs a n cap) :=
  build (programs a n cap) (exact_generated a n cap)

def wires := lastWire p (work n) (a.uniform.time n) (compile a n cap).room

def pieces (z : Packet p (users n) cap) : Pieces p (wires a n cap) :=
  (compile a n cap).output z

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
