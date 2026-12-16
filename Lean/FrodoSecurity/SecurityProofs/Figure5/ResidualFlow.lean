import SecurityProofs.Figure5.ResidualTree

/-!
A public control tree for the reference experiment. All randomness in the
digest, fallback, prekey and final tables has already been fixed. The only
secret operation in the real evaluation is the decapsulation check.
-/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section

inductive Flow (u : ℕ) (C S R : Type) : Type 1
  | stop
  | draw (X : Type) [Fintype X] [Nonempty X] (next : X → Flow u C S R)
  | read (x : Bits) (next : R → Flow u C S R)
  | issue (i : Fin u) (next : C × S → Flow u C S R)
  | dec (i : Fin u) (ct : C × S) (next : Option Bits → Flow u C S R)

variable {u : ℕ} {C S R M : Type}

def Fits : Flow u C S R → ℕ → ℕ → ℕ → Prop
  | .stop, _, _, _ => True
  | @Flow.draw _ _ _ _ _X _ _ next, n, g, d => ∀ v, Fits (next v) n g d
  | .read _ next, n, g, d => 0 < g ∧ ∀ v, Fits (next v) n (g-1) d
  | .issue _ next, n, g, d => 0 < n ∧ ∀ v, Fits (next v) (n-1) g d
  | .dec _ _ next, n, g, d => 0 < d ∧ ∀ v, Fits (next v) n g (d-1)

def Quota : Flow u C S R → (Fin u → ℕ) → Prop
  | .stop, _ => True
  | @Flow.draw _ _ _ _ _X _ _ next, n => ∀ v, Quota (next v) n
  | .read _ next, n => ∀ v, Quota (next v) n
  | .issue i next, n => 0 < n i ∧ ∀ v, Quota (next v) (fun j => if j = i then n j - 1 else n j)
  | .dec _ _ next, n => ∀ v, Quota (next v) n

abbrev Row (u : ℕ) (M S : Type) := Fin u → M → S → Bits
abbrev Enc (u : ℕ) (M R C : Type) := Fin u → M → R → C

/-- Public re-encryption of a previously queried input. -/
def reply (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R)
    (seen : Finset Bits) (i : Fin u) (ct : C × S) : Option Bits :=
  if h : ∃ m, row i m ct.2 ∈ seen ∧ ct.1 = enc i m (coins (row i m ct.2)) then
    some (row i (Classical.choose h) ct.2)
  else none

def frozen (b : Finset Bits) (known : Bits → R) (s : Finset Bits) (t : b → R) (x : Bits) :=
  if x ∈ s then known x else extend b known t x

def Clean (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M) (known : Bits → R)
    (seen : Finset Bits) : Prop :=
  ∀ i m s, row i m s ∈ seen → dec i (enc i m (known (row i m s))) = m

variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]

/-- A secret-key check not justified by a public row stops on acceptance.
Issued rows cannot accept on a permitted query when user digests differ. -/
def actual (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M) (coins : Bits → R) :
    Flow u C S R → Finset Bits → Finset Bits → ℝ
  | .stop, _, _ => 0
  | @Flow.draw _ _ _ _ _X _ _ next, hid, seen => mean fun v => actual row enc dec coins (next v) hid seen
  | .read x next, hid, seen =>
      if x ∈ hid then 1 else actual row enc dec coins (next (coins x)) hid (insert x seen)
  | .issue i next, hid, seen => mean fun m : M => mean fun s : S =>
      let x := row i m s
      if x ∈ seen ∨ x ∈ hid then 1 else
        actual row enc dec coins (next (enc i m (coins x), s)) (insert x hid) seen
  | .dec i ct next, hid, seen =>
      let m := dec i ct.1
      let x := row i m ct.2
      if x ∈ hid then actual row enc dec coins (next none) hid seen
      else if ct.1 = enc i m (coins x) then
        if x ∈ seen then actual row enc dec coins (next (some x)) hid seen else 1
      else actual row enc dec coins (next none) hid seen

variable [Fintype R] [Nonempty R]

/-- One common CPA bit. On the true branch each challenge encrypts its
independent random target, on the false branch a fixed dummy. -/
def trial (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R) (dummy : M) (bit : Bool) :
    Flow u C S R → Finset Bits → Finset Bits → ℝ
  | .stop, _, _ => 0
  | @Flow.draw _ _ _ _ _X _ _ next, hid, seen => mean fun v => trial row enc coins dummy bit (next v) hid seen
  | .read x next, hid, seen =>
      if x ∈ hid then 1 else trial row enc coins dummy bit (next (coins x)) hid (insert x seen)
  | .issue i next, hid, seen => mean fun m : M => mean fun s : S =>
      let x := row i m s
      if x ∈ seen ∨ x ∈ hid then 1 else mean fun r : R =>
        trial row enc coins dummy bit (next (enc i (if bit then m else dummy) r,s)) (insert x hid) seen
  | .dec i ct next, hid, seen =>
      trial row enc coins dummy bit (next (reply row enc coins seen i ct)) hid seen

end
end Frodo.Security.Figure5Matching
