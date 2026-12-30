import DispatchLayout
import MonitorMatch

/-! Emit the commands for an entire merged script from a synchronized
schedule. Its length is indexed by the number of probes. -/
namespace Frodo.Security.SeedOnly.PrivateCoins.Dispatch
open Frodo Figure5Expansion QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open SparseDB Assembly RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5500
set_option linter.unusedSectionVars false

structure Slot (p : Profile) (Y K : Type) [Fintype K] (r : ℕ) where
  before : Dispatch p Y K r
  test : Dispatch p Y K r
  oracle : Dispatch p Y K r
  ready : Finset K

structure Schedule (p : Profile) (Y K : Type) [Fintype K] (r q : ℕ) where
  first : Dispatch p Y K r
  body : Fin q → Slot p Y K r
  decide : Dispatch p Y K r
  event : Finset K

variable {p : Profile} {Y I K J M H : Type} [Fintype Y] [Fintype I] [Fintype K]
    {w : I → ℕ} {B r q k : ℕ} {msg : H → J → M}
    (code : Y ↪ (Fin r → Bool)) (h : Tape p) (T : Table p)
    (e : Layout w B K) (m : J → M)

def Slot.emit (d : Slot p Y K r) : Assembly.Cell p (Y × K) where
  before := d.before.compile code
  test := d.test.compile code
  oracle := d.oracle.compile code
  ready := Control.unionEvent fun _ : Y => d.ready

def Schedule.emit (d : Schedule p Y K r q) (initial : Y × K) (startup : Program p (Y × K)) :
    Assembly.Script p (Y × K) where
  initial := initial
  boot := .seq startup (d.first.compile code)
  cells := List.ofFn fun i => (d.body i).emit code
  decide := d.decide.compile code
  event := Control.unionEvent fun _ : Y => d.event

theorem Schedule.length (d : Schedule p Y K r q) (initial : Y × K) (startup : Program p (Y × K)) :
    (d.emit code initial startup).cells.length = q := List.length_ofFn

private theorem match_list {X : Type*} {Z : Type*} {R : X → Z → Prop} {a : Fin q → X} {b : Fin q → Z}
    (step : ∀ i, R (a i) (b i)) : List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (step 0) (ih (fun i => step i.succ))

theorem Schedule.prepared (d : Schedule p Y K r q) (s : Y → Control.Script I J M H msg q k)
    (initial : Y × K) (startup : Program p (Y × K)) (v : State (Y × I))
    (hv : Within (right w) 0 v)
    (init : RewindAmplify.prepared (gate h T startup) initial = (e.record Y).pack v)
    (ok : ∀ y, ImplementsGate e (s y).first (gate h T (d.first.atBits (code y)))) :
    RewindAmplify.prepared (gate h T (d.emit code initial startup).boot) initial =
      (e.record Y).pack ((Control.Script.merge s).first v) := by
  change gate h T (d.first.compile code) (RewindAmplify.prepared (gate h T startup) initial) = _
  rw [init]
  exact first_gate d.first code h T e s ok v (live_mono hv (Nat.zero_le _))


def Slot.branch (d : Slot p Y K r) (y : Y) : Assembly.Cell p K where
  before := d.before.atBits (code y)
  test := d.test.atBits (code y)
  oracle := d.oracle.atBits (code y)
  ready := d.ready

theorem Slot.matches_merged (d : Slot p Y K r) (a : Y → Control.Line I J M H msg k)
    (ok : ∀ y, Matches e h T m (a y).probe (d.branch code y)) :
    Matches (e.record Y) h T m (Control.Line.merge a).probe (d.emit code) :=
  ⟨prepare_gate d.before code h T e a (fun y => (ok y).1),
   reference_gate d.oracle code h T e a (fun y => (ok y).2.1),
   mark_test d.test code h T e a m (ready:=d.ready) (fun y => (ok y).2.2)⟩

/-- These are local conditions on the input state and the operations
of each branch. The tape and table are identical across branches. -/
structure Agrees (d : Schedule p Y K r q) (s : Y → Control.Script I J M H msg q k)
    (initial : Y × K) (startup : Program p (Y × K)) (v : State (Y × I)) : Prop where
  init : prepared (gate h T startup) initial = (e.record Y).pack v
  first : ∀ y, ImplementsGate e (s y).first (gate h T (d.first.atBits (code y)))
  body : ∀ j y, Matches e h T m ((s y).body j).probe ((d.body j).branch code y)
  decision : ∀ y, Detects e (s y).event (gate h T (d.decide.atBits (code y))) d.event

open private Control.prepare_exists from ControlCompile

private theorem plan_input (s : Control.Script I J M H msg q k)
    (i : I) (v : State I) (unit : ‖v‖ = 1) :
    (s.toCompiled i v unit).plan.input = s.first v := by
  change s.first ((Control.prepare_exists i v unit).choose (EuclideanSpace.single i 1)) = _
  rw [(Control.prepare_exists i v unit).choose_spec]

variable (d : Schedule p Y K r q) (s : Y → Control.Script I J M H msg q k)
    (initial : Y × K) (startup : Program p (Y × K)) (v : State (Y × I))
    (i : Y × I) (unit : ‖v‖ = 1)

theorem Schedule.compatible
    (hv : Within (right w) 0 v) (ok : Agrees code h T e m d s initial startup v) :
    Compatible (e.record Y) h T m ((Control.Script.merge s).toCompiled i v unit).plan
      (d.emit code initial startup) := by
  constructor
  · rw [plan_input]
    exact d.prepared code h T e s initial startup v hv ok.init ok.first
  · apply match_list (R:=Matches (e.record Y) h T m) (a:=fun j => ((Control.Script.merge s).body j).probe)
      (b:=fun j => (d.body j).emit code)
    intro j
    exact
        (d.body j).matches_merged code h T e m (fun y => (s y).body j) (ok.body j)
  · exact event_test d.decide code h T e s (ready:=d.event) ok.decision

theorem Schedule.correct [Fintype M]
    (hv : Within (right w) 0 v) (ok : Agrees code h T e m d s initial startup v)
    (good : ∀ y, Good w (s y)) (bound : 2*q ≤ B) :
    Hybrid.win ((((d.emit code initial startup).compile q).atTape h).output T .once) =
      Hybrid.win (Public.readout ((Control.Script.merge s).toCompiled i v unit).plan m .once) :=
  (d.compatible code h T e m s initial startup v i unit hv ok).correct
    (script_safe _ i v unit (Good.merge good) hv) List.length_ofFn bound

end
end Frodo.Security.SeedOnly.PrivateCoins.Dispatch
