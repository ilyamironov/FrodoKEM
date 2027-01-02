import RouteReadLeaf
import QAdaptive

/-! Every branch of an emitted adaptive controller uses exact public
gates, including refusals, challenge overflow, and all reply continuations. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c : ℕ}

open Source Source.Adaptive Compact Games
open QuantumChallengeCell QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "J" => GHS5.Slot u c
variable (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p))

theorem good_send (T : Table p) (g : G₁ p) (r : Command p w u)
    (k : Reply p → History p u c → Target p w u c)
    (h : History p u c) (l : List J)
    (ih : ∀ y j s, Good p (Transport.realize V (k y j) s)) :
    Good p (Transport.realize V (send T g r k h) l) := by
  cases r with
  | idle => exact ih _ _ _
  | gate x =>
    rw [send,Transport.realize,Good]
    exact ⟨(Exact.localGate T x).work,ih _ _ _⟩
  | expand =>
    rw [send,Transport.realize,Good]
    exact ⟨(Exact.expansion w T).work,ih _ _ _⟩
  | transform =>
    rw [send,Transport.realize,Good,Transport.realize,Good,Transport.realize]
    refine ⟨(Exact.id p (Wires p w)).work,(Exact.fixed p _ _).work,?_⟩
    split
    · rw [Good]
      exact ⟨Exact.id p _,(Exact.g₂ w T V.tables.pre).trans
        (Exact.fixed p (QuantumMeasuredParallel.finalHash (W:=Aux p w) (0 : Fin 1))
          V.tables.final).work,ih _ _ _⟩
    · trivial
  | observe i =>
    rw [send,Transport.realize,Good]
    rintro (y|_)
    · exact ih _ _ _
    · trivial
  | challenge i =>
    rw [send]
    split
    · rw [Transport.realize]
      exact ih _ _ _
    · trivial
  | submit i ct =>
    rw [send,Transport.realize]
    split
    · exact ih _ _ _
    rw [Good]
    rintro (_|x)
    · trivial
    · exact fun k => ih _ _ _

theorem good_execute [NeZero u] (T : Table p) (g : G₁ p)
    (ls : List (Layer p w u)) (s : Line p w u) (h : History p u c) (l : List J) :
    Good p (Transport.realize V (execute T g ls s h) l) := by
  induction ls generalizing s h l with
  | nil => trivial
  | cons x xs ih =>
    rw [execute]
    exact good_send V T g _ _ h l (fun _ _ _ => ih _ _ _)

variable {users work : ℕ → ℕ}

theorem good_generated (a : Source.Family p users work) (n : ℕ) [NeZero (users n)] {cap : ℕ}
    (V : Transport.View (users n) cap (Field p) (Field p) (Salt p) (Seed p) (Body p))
    (pubs : Fin (users n) → Pub p) (T : Table p) (g : G₁ p) :
    Good p (Transport.realize V (Wire.emit g (Parallel.compile ((a.strategy n T).play pubs))
      Hist.empty) []) := by
  rw [← generated]
  exact good_execute V T g _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
