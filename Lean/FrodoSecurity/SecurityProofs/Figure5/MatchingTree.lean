import SecurityProofs.Shared.DeferredSampling

/-! A classical trace with all randomness except prekeys and local draws fixed.
Issuance records an address without showing its prekey to the continuation.
A read exposes a prekey. Ordinary final-hash accesses are distinguished from
the selected fallback branch, so the latter alone consumes the rejection budget. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section

abbrev Bits := List Bool
abbrev Entry (C S : Type) := (C × S) × Bits

inductive Tree (C S K : Type) : Type 1
  | stop
  | draw (X : Type) [Fintype X] [Nonempty X] (next : X → Tree C S K)
  | read (x : Bits) (next : K → Tree C S K)
  | issue (row : S → C × Bits) (next : S → Tree C S K)
  | ordinary (a : Bits) (next : Tree C S K)
  | reject (ct : C × S) (fb : K) (next : Tree C S K)

variable {C S K : Type}

/-- On every branch, at most n more challenges and q more rejections.
The finite set b covers all challenge derivation inputs. -/
def Good (b : Finset Bits) : Tree C S K → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | @Tree.draw _ _ _ _X _ _ next, n, q => ∀ v, Good b (next v) n q
  | .read _ next, n, q => ∀ v, Good b (next v) n q
  | .issue row next, n, q => 0 < n ∧ ∀ s, (row s).2 ∈ b ∧ Good b (next s) (n-1) q
  | .ordinary _ next, n, q => Good b next n q
  | .reject _ _ next, n, q => 0 < q ∧ Good b next n (q-1)

def addresses (encode : C × S → K → Bits) (k : Bits → K) (log : List (Entry C S)) : Finset Bits :=
  (log.map fun e => encode e.1 (k e.2)).toFinset

variable [Fintype S] [Nonempty S]

/-- With full = false the residual observer retains all ordinary reads
and only those rejection overlaps whose derivation row was previously read. -/
def score (encode : C × S → K → Bits) (full : Bool) (k : Bits → K) :
    Tree C S K → List (Entry C S) → Finset Bits → ℝ
  | .stop, _, _ => 0
  | @Tree.draw _ _ _ _X _ _ next, log, seen => mean fun v => score encode full k (next v) log seen
  | .read x next, log, seen => score encode full k (next (k x)) log (insert x seen)
  | .issue row next, log, seen => mean fun s =>
      score encode full k (next s) ((((row s).1,s),(row s).2) :: log) seen
  | .ordinary a next, log, seen =>
      if a ∈ addresses encode k log then 1 else score encode full k next log seen
  | .reject ct fb next, log, seen =>
      if encode ct fb ∈ addresses encode k (if full then log else log.filter (fun e => e.2 ∈ seen))
      then 1 else score encode full k next log seen

end
end Frodo.Security.Figure5Matching
