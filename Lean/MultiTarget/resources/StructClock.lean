import StructDepth
import QAdaptive

/-! The path bound uses the actual output of the source description
machine. There is no bound on the size of the unfolded tree. -/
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

open Transport (Steps)
theorem steps_send (T : Table p) (g : G₁ p)
    (r : Command p w u) (k : Reply p → History p u c → Target p w u c)
    (h : History p u c) (d : ℕ) (ih : ∀ y j, Steps (k y j) d) :
    Steps (send T g r k h) (d+4) := by
  cases r with
  | idle => exact .more (ih _ _) (Nat.le_add_right _ _)
  | gate _ | expand => exact .gate _ (.more (ih _ _) (Nat.le_add_right _ _))
  | transform => exact .gate _ (.gate _ (.lane _ _ (.more (ih _ _) (Nat.le_add_right _ _))))
  | observe i => exact .observe _ (fun _ => .more (ih _ _) (Nat.le_add_right _ _))
  | challenge i =>
    rw [send]
    split
    · exact .challenge _ (fun _ => .more (ih _ _) (Nat.le_add_right _ _))
    · exact .done _ _
  | submit i ct => exact .decap _ _ _ (fun _ => ih _ _)

open Compact
variable [NeZero u]
theorem steps_execute (T : Table p) (g : G₁ p)
    (ls : List (Layer p w u)) (s : Line p w u) (h : History p u c) :
    Steps (execute T g ls s h) (4 * ls.length) := by
  induction ls generalizing s h with
  | nil => exact .done _ _
  | cons x xs ih =>
    rw [execute, List.length_cons, Nat.mul_succ]
    exact steps_send _ _ _ _ _ _ (fun _ _ => ih _ _)

variable {users work : ℕ → ℕ} (a : Family p users work) (n : ℕ) [NeZero (users n)]

theorem timed_generated (cap : ℕ) (pubs : Fin (users n) → Pub p) (T : Table p) (g : G₁ p) :
    Steps (Wire.emit g (Parallel.compile ((a.strategy n T).play pubs)) (Hist.empty (limit:=cap)))
      (4 * a.uniform.time n) := by
  rw [← generated]
  exact .more (steps_execute T g (layers a n pubs) _ _)
    (Nat.mul_le_mul_left _ (generated_size a n pubs).1)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
