import MatSplit
import MonitorWork

/-! # Charges after two-level decomposition

The compiler leaves oracle instructions intact. Each fixed operation
costs at most the square of the basis dimension in the new alphabet.
The same bound applies to the program with both sweeps and the flag
writes when charging those writes as blocks, as in MonitorWork. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
open Frodo Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q : ℕ}

def factor (p : Profile) (n : ℕ) := dimension p n * dimension p n

private theorem increase (p : Profile) (n y : ℕ) : y ≤ factor p n * y := by
  have pos : 0 < dimension p n := Fintype.card_pos_iff.mpr ⟨initial p n⟩
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pos)

def Listing.size (L : Listing p n q) :=
  L.boot.length + (∑ i, ((L.cells i).before.length + (L.cells i).test.length +
    (L.cells i).after.length)) + L.tail.length

def SplitListing.size (L : SplitListing p n q) :=
  L.boot.length + (∑ i, ((L.cells i).before.length + (L.cells i).test.length +
    (L.cells i).after.length)) + L.tail.length

theorem expand_size (L : Listing p n q) : (expand L).size ≤ L.size * factor p n := by
  simp only [SplitListing.size,Listing.size,expand,splitPiece,Nat.add_mul,Finset.sum_mul]
  refine Nat.add_le_add (Nat.add_le_add (split_length _) (Finset.sum_le_sum ?_)) ?_
  · intro i _
    refine Nat.add_le_add (Nat.add_le_add (split_length _) ?_) (split_length _)
    rw [Nat.mul_comm]
    exact increase ..
  · rw [Nat.mul_comm]
    exact increase ..

theorem fixed_price {K : Type} [Fintype K] (a : Program p K) (v x : ℕ)
    {y z : ℕ} (le : y ≤ z) : a.weighted v x y ≤ a.weighted v x z := by
  induction a with
  | block a =>
    rw [Program.weighted,Program.weighted,Shared.Circuit.price,Shared.Circuit.price]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  | lookup => exact le_rfl
  | seq _ _ ih jh => exact Nat.add_le_add ih jh
  | inverse _ ih => exact ih

private theorem rotation_price (xs : List (TwoLevel.Step (Register p n)))
    (ys : List (Atom p n)) (v x y : ℕ) :
    (emit (xs.map Atom.pair ++ ys)).weighted v x y =
      xs.length * y + (emit ys).weighted v x y := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change y + (emit (xs.map Atom.pair ++ ys)).weighted v x y = _
    rw [ih,List.length_cons,Nat.succ_mul]
    omega

theorem split_weight (xs : List (Instruction p n)) (v x y : ℕ) :
    (emit (split xs)).weighted v x y ≤ (lower xs).weighted v x (factor p n*y) := by
  induction xs with
  | nil => exact increase p n y
  | cons a xs ih =>
    cases a with
    | plain op => exact Nat.add_le_add (fixed_price op.lower v x (increase p n y)) ih
    | fixed U =>
      change (emit ((TwoLevel.split U).map Atom.pair ++ split xs)).weighted v x y ≤
        factor p n*y + (lower xs).weighted v x (factor p n*y)
      rw [rotation_price]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (TwoLevel.split_bound U)) ih

theorem split_reads (xs : List (Instruction p n)) (v x : ℕ) :
    (emit (split xs)).weighted v x 0 = (lower xs).weighted v x 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | plain op => exact congrArg (fun n => op.lower.weighted v x 0 + n) ih
    | fixed U =>
      change (emit ((TwoLevel.split U).map Atom.pair ++ split xs)).weighted v x 0 =
        0 + (lower xs).weighted v x 0
      rw [rotation_price, Nat.mul_zero, ih]

theorem sum_mono (f g : Fin q → ℕ) (le : ∀ i, f i ≤ g i) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (le 0) (ih _ _ fun i => le i.succ)

theorem script_weight (L : Listing p n q) (t v x y : ℕ) :
    ((split_script L).compile t).program.weighted v x y ≤
      ((script L).compile t).program.weighted v x (factor p n*y) := by
  rw [Assembly.Script.compile_cost, Assembly.Script.compile_cost]
  simp only [split_script, SplitListing.script, expand, script, List.length_ofFn,
    List.map_ofFn, Function.comp_def, Assembly.Cell.cost, SplitPiece.cell, splitPiece, cell]
  have hy := increase p n y
  refine Nat.add_le_add (Nat.add_le_add (split_weight ..) (Nat.mul_le_mul_left _
    (Nat.add_le_add (sum_mono _ _ ?_) (fixed_price _ v x hy)))) (Nat.mul_le_mul_left _ hy)
  intro i
  exact Nat.add_le_add (Nat.add_le_add (split_weight ..)
    (Nat.mul_le_mul_left _ (fixed_price _ v x hy))) (split_weight ..)

theorem script_reads (L : Listing p n q) (t v x : ℕ) :
    ((split_script L).compile t).program.weighted v x 0 =
      ((script L).compile t).program.weighted v x 0 := by
  rw [Assembly.Script.compile_cost, Assembly.Script.compile_cost]
  simp only [split_script, SplitListing.script, expand, script, List.length_ofFn,
    List.map_ofFn, Function.comp_def, Assembly.Cell.cost, SplitPiece.cell, splitPiece, cell,
    split_reads (p:=p) (n:=n)]

theorem script_calls (L : Listing p n q) (t : ℕ) :
    ((split_script L).compile t).program.calls = ((script L).compile t).program.calls := by
  rw [Program.weighted_calls,Program.weighted_calls,script_reads]

theorem script_queries (L : Listing p n q) (t : ℕ) (h : Tape p) :
    (((split_script L).compile t).program.lower h).queries =
      (((script L).compile t).program.lower h).queries := by
  rw [Shared.Circuit.queries,Shared.Circuit.queries,Program.weighted_lower,
    Program.weighted_lower,script_reads]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
