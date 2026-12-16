import SecurityProofs.Figure5.MatchingTables

/-! Separate ordinary final queries from accesses to the derivation inputs. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section

variable {C S K : Type}

/-- Count public final-hash calls and accepted decapsulations together. -/
def FinalBudget (full : Bool) (b : Finset Bits) : Tree C S K → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | @Tree.draw _ _ _ _X _ _ next, n, q => ∀ v, FinalBudget full b (next v) n q
  | .read _ next, n, q => ∀ v, FinalBudget full b (next v) n q
  | .issue row next, n, q => 0 < n ∧ ∀ s, (row s).2 ∈ b ∧ FinalBudget full b (next s) (n-1) q
  | .ordinary _ next, n, q => 0 < q ∧ FinalBudget full b next n (q-1)
  | .reject _ _ next, n, q => if full then 0 < q ∧ FinalBudget full b next n (q-1) else FinalBudget full b next n q

variable [Fintype S] [Nonempty S]

/-- Any read of a challenge derivation input, in either order. -/
def readRisk (k : Bits → K) : Tree C S K → Finset Bits → Finset Bits → ℝ
  | .stop, _, _ => 0
  | @Tree.draw _ _ _ _X _ _ next, issued, seen =>
      mean fun v => readRisk k (next v) issued seen
  | .read x next, issued, seen =>
      if x ∈ issued then 1 else readRisk k (next (k x)) issued (insert x seen)
  | .issue row next, issued, seen => mean fun s =>
      if (row s).2 ∈ seen then 1 else readRisk k (next s) (insert (row s).2 issued) seen
  | .ordinary _ next, issued, seen => readRisk k next issued seen
  | .reject _ _ next, issued, seen => readRisk k next issued seen

end
end Frodo.Security.Figure5Matching
