import Selector.Budget
import Selector.ClassicalBudget
import Selector.FigureKeys
import SecurityProofs.Quantum.RewindWork
import Mathlib.Data.Nat.Log

/-!
# A common interface to the tagged Frodo expansion table

A row is the entire byte string at one tag and one seed. Both evaluators
interpret calls against the same table. The table is an argument of the
interpreter only. Unused padding bytes in the raw model are ignored.
-/
namespace Frodo.Security.Shared
open Frodo Figure5Profile Figure5Expansion Figure5Matching
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5000

def classicalWork (queries locals queryPrice localPrice : ℕ) :=
  queries * queryPrice + locals * localPrice

def work (L queries locals queryPrice localPrice : ℕ) :=
  (2*L-1) * (queries*queryPrice + locals*localPrice) + 2*(L-1)*localPrice

def space (workspace scratch : ℕ) := workspace + scratch

abbrev Address (p : Profile) := Seed p ⊕ Seed p
abbrev Answer (p : Profile) := Row p .key ⊕ Row p .enc

variable {p : Profile}

/-- Common response format before encoding. The tag determines the row width. -/
def read (T : Table p) : Address p → Answer p
  | .inl s => .inl (T .key s)
  | .inr s => .inr (T .enc s)

def pad (T : Table p) : RawTable p
  | .inl s => (T .key s, Vector.replicate _ 0)
  | .inr s => (Vector.replicate _ 0, T .enc s)

@[simp] theorem unpack_pad (T : Table p) : unpack p (pad T) = T := by
  funext tag seed
  cases tag <;> rfl

def project : Address p → Buffers p → Answer p
  | .inl _, v => .inl v.1
  | .inr _, v => .inr v.2

theorem read_unpack (T : RawTable p) (a : Address p) :
    read (unpack p T) a = project a (T a) := by
  cases a <;> rfl

/-- A deterministic classical stage after fixing independent coins and
public input. Branching is allowed after every answer. -/
inductive Program (p : Profile) (A : Type)
  | done (x : A)
  | step (rest : Program p A)
  | ask (a : Address p) (k : Answer p → Program p A)

namespace Program
variable {A B : Type}

def run (T : Table p) : Program p A → A
  | .done x => x
  | .step t => run T t
  | .ask a k => run T (k (read T a))

def charge (T : Table p) (q l : ℕ) : Program p A → ℕ
  | .done _ => 0
  | .step t => charge T q l t + l
  | .ask a k => charge T q l (k (read T a)) + q

inductive Within : Program p A → ℕ → ℕ → Prop
  | done (x : A) {q l} : Within (.done x) q l
  | step {t q l} (h : Within t q l) : Within (.step t) q (l+1)
  | ask (a : Address p) (k : Answer p → Program p A) {q l}
      (h : ∀ y, Within (k y) q l) : Within (.ask a k) (q+1) l

variable {t : Program p A} {q l : ℕ}

theorem cost_le (h : Within t q l) (T : Table p) (x y : ℕ) :
    charge T x y t ≤ classicalWork q l x y := by
  unfold classicalWork
  induction h with
  | done => exact Nat.zero_le _
  | step _ ih => rw [charge, Nat.succ_mul]; omega
  | ask a k _ ih => rw [charge, Nat.succ_mul]; have := ih (read T a); omega

theorem independent (h : Within t 0 l) (T U : Table p) : run T t = run U t := by
  generalize e : 0 = q at h
  induction h with
  | done => rfl
  | step _ ih => exact ih e
  | ask => cases e

theorem Within.mono (h : Within t q l) {r s : ℕ} (hq : q ≤ r) (hl : l ≤ s) :
    Within t r s := by
  induction h generalizing r s with
  | done x => exact .done x
  | step _ ih =>
    cases s with
    | zero => omega
    | succ s => exact .step (ih hq (by omega))
  | ask a k _ ih =>
    cases r with
    | zero => omega
    | succ r => exact .ask a k (fun x => ih x (by omega) hl)

def bind (k : A → Program p B) : Program p A → Program p B
  | .done x => k x
  | .step t => .step (bind k t)
  | .ask a next => .ask a (fun y => bind k (next y))

theorem run_bind (T : Table p) (k : A → Program p B) (s : Program p A) :
    run T (bind k s) = run T (k (run T s)) := by
  induction s with
  | done => rfl
  | step _ ih => exact ih
  | ask a _ ih => exact ih (read T a)

theorem bind_bound {k : A → Program p B} {r s : ℕ}
    (h : Within t q l) (hk : ∀ x, Within (k x) r s) :
    Within (bind k t) (q+r) (l+s) := by
  induction h with
  | done x => exact Within.mono (hk x) (Nat.le_add_left ..) (Nat.le_add_left ..)
  | step _ ih => rw [Nat.succ_add]; exact .step ih
  | ask a _ _ ih => rw [Nat.succ_add]; exact .ask a _ ih

/-- The caller sees just the designated row. Fillers carry no information. -/
def buffer : Answer p → Buffers p
  | .inl v => (v, Vector.replicate _ 0)
  | .inr v => (Vector.replicate _ 0, v)

def one (a : Address p) (f : Buffers p → A) : Program p A :=
  .ask a fun v => .step (.done (f (buffer v)))

theorem one_bound (a : Address p) (f : Buffers p → A) : Within (one a f) 1 1 :=
  .ask a _ (fun _ => .step (.done _))

theorem one_run (T : Table p) (a : Address p) (f : Buffers p → A) :
    run T (one a f) = f (pad T a) := by
  cases a <;> rfl

variable (base : Ietf.Primitives) (pk : Pub p) (m : Field p) (r : Seed p)

def encryption : Program p (Body p) := one (.inr r) (encryptBuffer p base pk m r)

theorem encryption_eq (T : Table p) :
    run T (encryption base pk m r) = (pke p (primitives p base T)).encrypt pk m r := by
  have h := raw_enc p base (pad T) pk m r
  rw [unpack_pad] at h
  exact (one_run _ _ _).trans h.symm

variable (z : Ietf.Bytes 16)

def publicKey : Program p (Pub p) :=
  one (.inl r) fun v =>
    let o := AlgebraicIetf.ops p (primitives p base (unpack p (fun _ => v)))
    (Algebraic.pkeKeygen o (o.matrixSeed z) r).1

theorem publicKey_eq (T : Table p) :
    run T (publicKey base r z) =
      let o := AlgebraicIetf.ops p (primitives p base T)
      (Algebraic.pkeKeygen o (o.matrixSeed z) r).1 := by
  have h := raw_key p base (pad T) z r
  rw [unpack_pad] at h
  unfold publicKey
  rw [one_run]
  exact (raw_key p base (fun _ => pad T (.inl r)) z r).trans h.symm

end Program

end
end Frodo.Security.Shared
