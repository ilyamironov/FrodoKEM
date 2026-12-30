import ClassicalGame

/-! A finite adaptive CPA program with private randomness and a shared random
function on bit strings. The finite address cover occurs only in proofs. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5ResidualCPA
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask from SecurityProofs.Figure5.ResidualCPA

inductive Tree (O : Type) (u : ℕ) (M C : Type) : Type 1
  | done (v : Bool)
  | draw (X : Type) [Fintype X] [Nonempty X] (k : X → Tree O u M C)
  | challenge (i : Fin u) (m₀ m₁ : M) (k : C → Tree O u M C)
  | read (x : Bits) (k : O → Tree O u M C)

abbrev Cache (O : Type) := List (Bits × O)

variable {O M C : Type} {u : ℕ}

def fixed (T : Bits → O) : Tree O u M C → Result u M C Bool
  | .done v => pure v
  | @Tree.draw _ _ _ _ X _ _ k => Figure5ResidualCPA.sample (Games.uniform X) >>= fun z => fixed T (k z)
  | .challenge i m n k => Figure5ResidualCPA.ask i m n >>= fun c => fixed T (k c)
  | .read x k => fixed T (k (T x))

/-- No table size, domain membership decision or setup-dependent advice
is used to answer a random-function request. -/
def run [Fintype O] [Nonempty O] : Tree O u M C → Cache O → Result u M C Bool
  | .done v, _ => pure v
  | @Tree.draw _ _ _ _ X _ _ k, l => Figure5ResidualCPA.sample (Games.uniform X) >>= fun z => run (k z) l
  | .challenge i m n k, l => Figure5ResidualCPA.ask i m n >>= fun c => run (k c) l
  | .read x k, l =>
    match l.lookup x with
    | some y => run (k y) l
    | none => Figure5ResidualCPA.sample (Games.uniform O) >>= fun y => run (k y) ((x,y)::l)

def addresses [Fintype O] [Fintype C] : Tree O u M C → Finset Bits
  | .done _ => ∅
  | @Tree.draw _ _ _ _ _ _ _ k => Finset.univ.biUnion fun z => addresses (k z)
  | .challenge _ _ _ k => Finset.univ.biUnion fun c => addresses (k c)
  | .read x k => insert x (Finset.univ.biUnion fun y => addresses (k y))

/-- Count draws, challenges, and shared-table accesses including hits. -/
def Bound : Tree O u M C → ℕ → Prop
  | .done _, _ => True
  | @Tree.draw _ _ _ _ _ _ _ k, n => 0 < n ∧ ∀ z, Bound (k z) (n-1)
  | .challenge _ _ _ k, n => 0 < n ∧ ∀ c, Bound (k c) (n-1)
  | .read _ k, n => 0 < n ∧ ∀ y, Bound (k y) (n-1)

/-- One operation covers dispatch and, on a miss, sampling and insertion.
Charge up to one extra operation per live entry examined by list lookup.
The terminal test includes a return operation. -/
def Checked (price : ℕ) : Tree O u M C → Cache O → ℕ → ℕ → Prop
  | .done _, l, t, m => price ≤ t ∧ l.length ≤ m
  | @Tree.draw _ _ _ _ _ _ _ k, l, t, m => price ≤ t ∧ l.length ≤ m ∧
      ∀ z, Checked price (k z) l (t-price) m
  | .challenge _ _ _ k, l, t, m => price ≤ t ∧ l.length ≤ m ∧
      ∀ c, Checked price (k c) l (t-price) m
  | .read x k, l, t, m =>
    let r := price*(l.length+1)
    r ≤ t ∧ l.length ≤ m ∧
      match l.lookup x with
      | some y => Checked price (k y) l (t-r) m
      | none => ∀ y, Checked price (k y) ((x,y)::l) (t-r) m

def work (price n : ℕ) := price * (n+1)^2
def space (width n : ℕ) := width * (n+1)

theorem checked_from (price : ℕ) (a : Tree O u M C) (l : Cache O) (n t m : ℕ)
    (bound : Bound a n) (entries : l.length + n ≤ m) (budget : price*(m+1)*(n+1) ≤ t) :
    Checked price a l t m := by
  have one : price ≤ price*(m+1) := by rw [Nat.mul_succ]; omega
  have first : price*(m+1) ≤ t := by rw [Nat.mul_succ] at budget; omega
  induction a generalizing l n t with
  | done => exact ⟨by omega, by omega⟩
  | draw X k ih | challenge _ _ _ k ih =>
    obtain ⟨pos, rest⟩ := bound
    rw [Nat.mul_succ] at budget
    refine ⟨by omega, by omega, fun z => ih z l (n-1) (t-price) (rest z) (by omega) ?_ ?_⟩
    · rw [Nat.sub_add_cancel pos]; omega
    · have extra := Nat.mul_le_mul_left (price*(m+1)) pos
      rw [Nat.mul_one] at extra
      omega
  | read x k ih =>
    obtain ⟨pos, rest⟩ := bound
    rw [Nat.mul_succ] at budget
    have extra := Nat.mul_le_mul_left (price*(m+1)) pos
    rw [Nat.mul_one] at extra
    have cost := Nat.mul_le_mul_left price (show l.length+1 ≤ m+1 by omega)
    simp only [Checked]
    refine ⟨by omega, by omega, ?_⟩
    split
    · exact ih _ l (n-1) _ (rest _) (by omega)
        (by rw [Nat.sub_add_cancel pos]; omega) (by omega)
    · exact fun y => ih y ((x,y)::l) (n-1) _ (rest y) (by simp; omega)
        (by rw [Nat.sub_add_cancel pos]; omega) (by omega)

theorem run_checked (price width : ℕ) (a : Tree O u M C) (n : ℕ) (bound : Bound a n) :
    Checked price a [] (work price n) n ∧ width*n + width ≤ space width n := by
  exact ⟨checked_from price a [] _ _ _ bound (by simp) (by simp [work,pow_two,mul_assoc]),
    by simp [space,Nat.mul_succ]⟩

end
end Frodo.Security.Figure5Matching.Resources.Lazy
