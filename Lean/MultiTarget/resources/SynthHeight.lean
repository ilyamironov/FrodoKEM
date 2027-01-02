import RouteGenerated
import StructClock
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
open Games Rewind SHAKEMatrix
open Frodo.Security.SeedOnly.Wire
open QuantumDecapInstrument.Sequence
open Control.Structural

/-- Hidden tape values affect the gates, but never the number of
history records. The induction includes the exhausted-challenge case. -/
theorem send_height (T S : Table p) (g f : G₁ p)
    (r : Command p w u) (k l : Reply p → History p u c → Target p w u c)
    (h : History p u c)
    (ih : ∀ y j, Transport.height (k y j) = Transport.height (l y j)) :
    Transport.height (send T g r k h) = Transport.height (send S f r l h) := by
  cases r with
  | idle | gate _ | expand | transform => exact ih _ _
  | observe _ | submit _ _ => simp only [send,Transport.height,ih]
  | challenge i =>
    simp only [send]
    split
    · simp only [Transport.height,ih]
    · rfl

open Compact
variable [NeZero u]

theorem execute_height (T S : Table p) (g f : G₁ p)
    (ls : List (Layer p w u)) (s : Line p w u) (h : History p u c) :
    Transport.height (execute T g ls s h) = Transport.height (execute S f ls s h) := by
  induction ls generalizing s h with
  | nil => rfl
  | cons x xs ih =>
    rw [execute,execute]
    exact send_height _ _ _ _ _ _ _ _ (fun _ _ => ih _ _)

open MatrixOracle PrivateCoins
variable [LinearOrder (Derive p)]
variable {users work : ℕ → ℕ} (a : Family p users work) (n : ℕ)
    [NeZero (users n)] (cap : ℕ) [NeZero cap]

theorem height_public (z : Packet p (users n) cap) (h h' : Tape p) (T T' : Table p) :
    (Routed.Joint.programs a n cap z h T).height =
      (Routed.Joint.programs a n cap z h' T').height := by
  unfold Routed.Joint.programs
  dsimp only
  rw [← generated,← generated]
  exact execute_height _ _ _ _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
