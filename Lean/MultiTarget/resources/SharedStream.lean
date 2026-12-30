import SharedClassical
import LazyJoint

/-!
# Charging the actual lazy CPA test for its shared expansion calls

A public challenge is an external operation. A decapsulation may scan the
whole retained log. Only the source and these scans read the tagged table.
-/
namespace Frodo.Security.Shared
open Frodo Figure5Profile Figure5Expansion Figure5Matching Games Figure5Game
open Figure5Matching.Resources
open Frodo.KEM (Profile)
open OracleComp OracleSpec
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {p : Profile} {u cap : ℕ}
abbrev Sim (p : Profile) (u : ℕ) :=
  Lazy.Tree (Lazy.Cell (Field p) (Seed p) (Field p) (Field p)) u (Field p) (Body p)

/-- A fixed tree of instructions with two ways to use the expansion
oracle. The source can request a row directly. The matching scan can use
a deterministic, separately checked program. -/
inductive Access : ℕ → (Table p → Sim p u) → Prop
  | done {q} (v : Bool) : Access q (fun _ => .done v)
  | draw {q} (X : Type) [Fintype X] [Nonempty X] (k : X → Table p → Sim p u)
      (enough : ∀ y, Access q (k y)) : Access q (fun T => .draw X fun y => k y T)
  | challenge {q} (i : Fin u) (m n : Field p) (k : Body p → Table p → Sim p u)
      (enough : ∀ y, Access q (k y)) : Access q (fun T => .challenge i m n fun y => k y T)
  | hash {q} (x : Bits)
      (k : Lazy.Cell (Field p) (Seed p) (Field p) (Field p) → Table p → Sim p u)
      (enough : ∀ y, Access q (k y)) : Access q (fun T => .read x fun y => k y T)
  | oracle {q} (x : Address p) (k : Answer p → Table p → Sim p u)
      (enough : ∀ y, Access q (k y)) : Access (q+1) (fun T => k (read T x) T)
  | scan {q r} (s : Program p (Option Bits)) (bound : Program.Within s r (r+1))
      (k : Option Bits → Table p → Sim p u) (enough : ∀ y, Access q (k y)) :
      Access (q+r) (fun T => k (s.run T) T)
  | weaken {q r f} (h : Access q f) (le : q ≤ r) : Access r f

variable (base : Ietf.Primitives) (dummy : Field p)
    (pub : Fin u → Pub p) (fb : Fin u → Field p)
local notation "P" => fun T => pke p (primitives p base T)
local notation "Src" => Source u (Field p) (Seed p) (Field p) (Field p) (Body p) (Salt p)

theorem stream {A : Table p → OracleComp Src Bool} {b a : ℕ}
    (src : Reads b a A) (h : Hist u cap (Body p × Salt p)) (hid : List Bits)
    (q : Lazy.Log (Seed p)) (w : ℕ) (log : q.length + a ≤ w) :
    Access (b + a*w) (fun T =>
      Lazy.stream (P T) (wire p) dummy (parseRow p) pub fb (A T) h hid q) := by
  induction src generalizing h hid q with
  | pure | failure => exact .done false
  | lookup x k _ ih =>
    rw [Nat.succ_add]
    exact .oracle x (fun y T =>
      Lazy.stream (P T) (wire p) dummy (parseRow p) pub fb (k y T) h hid q)
        (fun y => ih y h hid q log)
  | @step b a i t k next ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have eq (T : Table p) :
        Lazy.stream (P T) (wire p) dummy (parseRow p) pub fb
          (OracleComp.lift (query (spec := Src) i t) >>= fun y => k y T) h hid q =
        Lazy.step (P T) (wire p) dummy (parseRow p) pub fb i t
          (fun y => Lazy.stream (P T) (wire p) dummy (parseRow p) pub fb (k y T)) h hid q := rfl
    simp only [eq]
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · apply Access.draw
      exact fun y => (ih y h hid q (by omega)).weaken (by omega)
    · apply Access.hash
      exact fun y => (ih y.1 h hid q (by omega)).weaken (by omega)
    · simp only [Lazy.step]
      by_cases bad : t ∈ hid
      · simp only [ite_eq_left bad]; exact .done true
      simp only [ite_eq_right bad]
      apply Access.hash
      exact fun y => (ih _ h hid (_::q) (by simp; omega)).weaken (by omega)
    · apply Access.hash
      exact fun y => (ih y.2.2.1 h hid q (by omega)).weaken (by omega)
    · simp only [Lazy.step]
      by_cases room : (h.entries t).length < cap
      · simp only [dite_eq_left room]
        apply Access.draw
        intro m
        apply Access.draw
        intro s
        apply Access.hash
        intro dg
        split
        · exact .done true
        apply Access.challenge
        intro c
        apply Access.draw
        exact fun z => (ih _ _ _ q (by omega)).weaken (by omega)
      · simp only [dite_eq_right room]; exact .done false
    · obtain ⟨i,ct⟩ := t
      simp only [Lazy.step]
      by_cases no : ct ∈ h.entries i
      · simp only [ite_eq_left no]; exact (ih none h hid q (by omega)).weaken (by omega)
      simp only [ite_eq_right no]
      apply Access.hash
      intro dg
      simp_rw [← Program.answer_eq]
      apply Access.weaken (q := b+a*w+q.length) _ (by omega)
      let finish := fun (v : Field p) (T : Table p) =>
        Lazy.Tree.read (encode (wire p) ct v)
          (fun y : Lazy.Cell (Field p) (Seed p) (Field p) (Field p) =>
            Lazy.stream (P T) (wire p) dummy (parseRow p) pub fb (k (some y.2.2.1) T) h hid q)
      refine Access.scan (q := b+a*w) _ (Program.answer_bound base (pub i) (parseRow p) dg.1 ct q)
        (fun result T => match result with
          | some x => .read x fun y => finish y.2.2.2 T
          | none => finish (fb i) T) ?_
      intro x
      cases x with
      | none =>
        apply Access.hash
        exact fun y => ih _ h hid q (by omega)
      | some x =>
        apply Access.hash
        intro y
        apply Access.hash
        exact fun z => ih _ h hid q (by omega)

/-- The monitored source budget applies pointwise to the actual lazy
program before interpreting its random-function reads. -/
theorem experiment {W : Type} (params : W → Ietf.Primitives)
    (A : W × Setup p → Attacker p u) (x : W) (g : SeedMap)
    (b a : ℕ) (src : Reads b a (fun T => A (x,g,T) pub)) :
    Access (b + a^2) (fun T => Lazy.experiment p u cap params A (x,g,T) pub) := by
  rw [sq]
  unfold Lazy.experiment Lazy.program
  apply Access.draw
  intro f
  exact stream (matrixFamily p (params x) g) _ pub f src _ [] [] a (by simp)

end
end Frodo.Security.Shared
