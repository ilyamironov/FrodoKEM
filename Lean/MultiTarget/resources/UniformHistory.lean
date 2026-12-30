import UniformControl
import UniformRuntime
import UniformTransition

/-! Compute the controller state from a supplied sequence of responses.
One bank per step suffices. The reverse traversal clears every bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}
open StepCircuit
variable [NeZero u]

abbrev Bank (p : Profile) (w u : ℕ) := Cursors p w u → Bool

abbrev Path (p : Profile) := List (Opcode p × Reply p)

def follow (r : Cursors p w u) (xs : Path p) :=
  xs.foldl (fun s v => updateState v.1 s v.2) r

/-- Replay the already issued commands and their replies to select
the next operation. Future commands and oracle values are unavailable. -/
def resume (T : Table p) (r : Cursors p w u) : List (Opcode p) → Path p → Act p w u
  | [], past => .done (Finset.univ.filter fun z => z.2.2.2 (follow r past).target)
  | op :: xs, past =>
    issue T (follow r past) op (fun y => resume T r xs (past ++ [(op,y)]))

theorem resume_eq (T : Table p) (r : Cursors p w u) (xs : List (Opcode p)) (past : Path p) :
    resume T r xs past = drive T xs (follow r past) := by
  induction xs generalizing past with
  | nil => rfl
  | cons op xs ih =>
    rw [resume,drive]
    simp only [ih,follow,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem Family.replay {users width : ℕ → ℕ} (a : Family p users width) (n : ℕ)
    [NeZero (users n)] (T : Table p) (pk : Fin (users n) → Pub p) :
    (a.fromMachine n T).play pk =
      resume T (start p (width n) (users n)) (a.code n pk) [] := by
  rw [a.fromMachine_eq,resume_eq,drive_eq]
  rfl

/-- At the end, copy the final state by one CNOT per state wire.
Each input reply bank is retained through the reverse sweep. -/
def trace (x out : Bank p w u) : Path p → Bank p w u × List (Bank p w u) × ℕ
  | [] => (fun i => out i ^^ x i,[],Fintype.card (Cursors p w u))
  | (op,y) :: xs =>
    let f := updateState (w:=w) (u:=u) op
    let z := StepCircuit.run f x (one y) (fun _ => false)
    let r := trace z out xs
    let clean := StepCircuit.run f x (one y) z
    (r.1,clean :: r.2.1,2 * (StepCircuit.circuit f).length + r.2.2)

/-- The response alphabet and the two fixed-size latch and reply
registers depend only on the cryptographic profile. -/
def states (p : Profile) (w u : ℕ) := (w+1)^3 * u * localCard p
def ticks (p : Profile) (w u k : ℕ) :=
  k * (2 * (states p w u * Fintype.card (Reply p))) + states p w u
def banks (p : Profile) (w u k : ℕ) :=
  (k+2) * states p w u + k * Fintype.card (Reply p)

theorem trace_clean (r : Cursors p w u) (out : Bank p w u) (xs : Path p) :
    trace (one r) out xs =
      ((fun i => out i ^^ one (follow r xs) i), List.replicate xs.length (fun _ => false),
        ticks p w u xs.length) := by
  induction xs generalizing r with
  | nil => simp [trace,ticks,states,state_card,follow]
  | cons v xs ih =>
    obtain ⟨op,y⟩ := v
    simp only [trace,run_twice]
    simp only [run_one,ih,StepCircuit.gate_count,List.length_cons,
      List.replicate_succ,follow,List.foldl_cons,state_card,ticks,states]
    congr 2
    ring

theorem one_step (op : Opcode p) (r : Cursors p w u) (y : Reply p) :
    StepCircuit.run (updateState op) (one r) (one y) (fun _ => false) = one (updateState op r y) :=
  StepCircuit.run_one _ _ _

theorem path_poly {width users k : ℕ → ℕ} (p : Profile)
    (hw : Poly width) (hu : Poly users) (hk : Poly k) :
    Poly (fun n => ticks p (width n) (users n) (k n)) ∧
    Poly (fun n => banks p (width n) (users n) (k n)) := by
  have s := ((((hw.add (Poly.const 1)).pow 3).mul hu).mul (Poly.const (localCard p)))
  have a := Poly.const (Fintype.card (Reply p))
  exact ⟨(hk.mul ((Poly.const 2).mul (s.mul a))).add s,
    ((hk.add (Poly.const 2)).mul s).add (hk.mul a)⟩

theorem Family.controller_poly {width users : ℕ → ℕ} (a : Family p users width)
    (hu : Poly users) :
    Poly (fun n => ticks p (width n) (users n) (a.uniform.time n)) ∧
    Poly (fun n => banks p (width n) (users n) (a.uniform.time n)) :=
  path_poly p a.width_poly hu a.uniform.polynomial

end
end Frodo.Security.SeedOnly.UniformGate.Source
