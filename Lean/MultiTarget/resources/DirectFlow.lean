import DirectPath
import UniformTranslateDecode

/-! Interleaved work, public expansion and binary observations. The
feedback is a conditional Hadamard or X. The same continuation runs in
both cases and can itself make further observations. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}


inductive Feedback
  | had | flip

def Feedback.command (i : Fin (w+1)) : Feedback → Command w
  | .had => .action (.had i)
  | .flip => .action (.flip i)

inductive Flow (w : ℕ)
  | finish (i : Fin (w+1))
  | apply (g : Command w) (rest : Flow w)
  | observe (i : Fin (w+1)) (b : Feedback) (rest : Flow w)

namespace Flow
def count : Flow w → ℕ
  | .finish _ => 0
  | .apply _ a => a.count
  | .observe _ _ a => a.count + 1

def output : Flow w → Fin (w+1)
  | .finish i => i
  | .apply _ a | .observe _ _ a => a.output

def cost : Flow w → ℕ
  | .finish _ => 0
  | .apply _ a | .observe _ _ a => a.cost + 1

theorem count_le (s : Flow w) : s.count ≤ s.cost := by
  induction s with
  | finish => exact le_rfl
  | apply g s ih => exact Nat.le_succ_of_le ih
  | observe i b s ih => exact Nat.succ_le_succ ih

variable (T : Table p)
def read (i : Fin (w+1)) (x : Wires p w) := x.2.2.2 i

def program : Flow w → Act p w u
  | .finish i => .done (Finset.univ.filter fun x => read i x)
  | .apply g a => .gate (meaning T g) (program a)
  | .observe i b a =>
    .observe (fun x => Source.blank p w (read i x)) (fun y =>
      if read 0 y then .gate (meaning T (b.command i)) (program a) else program a)

def paths : (a : Flow w) → Paths (Wires p w) a.count
  | .finish _ => Paths.stop _
  | .apply g a => (paths a).step (meaning T g)
  | .observe i b a =>
    Paths.split (read i) (fun v => if v then (paths a).step (meaning T (b.command i)) else paths a)

def add (g : Option (Command w)) (s : Flow w) : Flow w :=
  match g with
  | none => s
  | some a => .apply a s

def recognize : Opcode p → Option Feedback
  | .had => some .had
  | .x => some .flip
  | _ => none

variable [NeZero u]

def decode : List (Opcode p) → Cursors p w u → Option (Flow w)
  | [], r => some (.finish r.target)
  | op :: xs, r =>
    if r.skip then decode xs {r with skip := false}
    else match op with
    | .observe =>
      match xs with
      | [] => none
      | b :: ys => do
        let act ← recognize b
        let s ← decode ys r
        return .observe r.target act s
    | _ => do
      let (a,t) ← Translate.next r op
      let s ← decode xs t
      return add a s
termination_by xs _ => xs.length

private theorem watch_ok (r : Cursors p w u) (op : Opcode p) (b : Feedback)
    (h : recognize op = some b) (xs : List (Opcode p)) (hs : r.skip = false) :
    Source.step T r (Source.run T (op :: xs)) .observe =
      .observe (fun x => Source.blank p w (read r.target x)) (fun y =>
        if read 0 y then .gate (meaning T (b.command r.target)) (Source.run T xs r)
        else Source.run T xs r) := by
  rw [Source.step]
  congr 1
  funext y
  have eq : {r with skip := false} = r := by cases r; simp_all
  cases op <;> simp [recognize] at h <;> subst b <;>
    unfold read <;> cases hy : y.2.2.2 0 <;>
    simp [Source.run,eq,Feedback.command,Source.step,meaning,Gate.emit]

theorem decoded (xs : List (Opcode p)) (r : Cursors p w u) (s : Flow w)
    (h : decode xs r = some s) : Source.run T xs r = s.program T ∧ s.cost ≤ xs.length := by
  cases xs with
  | nil =>
    rw [decode,Option.some.injEq] at h
    subst s
    exact ⟨rfl,le_rfl⟩
  | cons op xs =>
    rw [Source.run]
    rw [decode.eq_def] at h
    dsimp only at h
    cases e : r.skip with
    | true =>
      rw [e,ite_eq_left rfl] at h
      rw [ite_eq_left rfl]
      have ih := decoded xs {r with skip := false} s h
      exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
    | false =>
      rw [e,ite_eq_right Bool.false_ne_true] at h
      rw [ite_eq_right Bool.false_ne_true]
      by_cases obs : op = .observe
      · subst op
        cases xs with
        | nil => contradiction
        | cons y ys =>
          change (recognize y).bind (fun b => (decode ys r).bind
            (fun a => some (observe r.target b a))) = some s at h
          obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h
          cases Option.some.inj he
          have ih := decoded ys r a ha
          rw [watch_ok T r y b hb ys e,ih.1]
          exact ⟨rfl,Nat.succ_le_succ (Nat.le_succ_of_le ih.2)⟩
      · have h' : (Translate.next r op).bind (fun v => (decode xs v.2).bind
            (fun a => some (add v.1 a))) = some s := by
          cases op <;> first | exact h | contradiction
        obtain ⟨⟨g,t⟩,hg,h'⟩ := Option.bind_eq_some_iff.mp h'
        obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h'
        cases Option.some.inj he
        have ih := decoded xs t a ha
        rw [Translate.step_ok T _ _ _ _ _ hg,ih.1]
        cases g with
        | none => exact ⟨rfl,Nat.le_succ_of_le ih.2⟩
        | some => exact ⟨rfl,Nat.succ_le_succ ih.2⟩
termination_by xs.length
end Flow
end
end Frodo.Security.SeedOnly.UniformGate.Direct
