import MatMachine
import MatSplitCost

/-! # Price of a machine instruction

A pair gate uses the forward and inverse preparation and one
controlled rotation. The block interpreter charges one terminal
identity per preparation, accounting for the two additional
operations in the bound on fixed work. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.MachineCode
open Frodo Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins TwoLevel Physical.HeaderGate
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

private theorem physical_weight (xs : List (Atom (Header p) n)) (v x y : ℕ) :
    (block (physical xs)).weighted v x y = (xs.length+1)*y := by
  induction xs with
  | nil => simp [physical,block,Program.weighted,Shared.Circuit.charge]
  | cons g xs ih =>
    change y + (block (physical xs)).weighted v x y = _
    rw [ih,List.length_cons]
    ring

theorem rotate_weight (s : TwoLevel.Step (Register p n)) (v x y : ℕ) :
    (rotate s).weighted v x y = (2 * (plan s).length + 3) * y := by
  simp only [rotate,Program.weighted,Shared.Circuit.charge]
  rw [physical_weight (p:=p) (plan s)]
  ring

private theorem increase (n y : ℕ) : y ≤ (58*n+51)*y :=
  Nat.le_mul_of_pos_left _ (by omega)

private theorem bump_weight (g : Op p n) (v x y : ℕ) :
    (Pulse.bump g).lower.weighted v x y = g.lower.weighted v x y := by
  cases g <;> rfl

private theorem block_weight (xs : List (Op p n)) (v x y : ℕ) :
    (block (xs.map Pulse.bump)).weighted v x y = (block xs).weighted v x y := by
  induction xs with
  | nil => rfl
  | cons g xs ih => exact congrArg₂ Nat.add (bump_weight g v x y) ih

private theorem one_le (g : Circuit.Atom p n) (v x y : ℕ) :
    (single g).weighted v x y ≤ (Circuit.lowerOne g.widen).weighted v x ((58*n+51)*y) := by
  cases g with
  | plain op =>
    change (Pulse.bump op).lower.weighted v x y ≤ op.lower.weighted v x _
    rw [bump_weight]
    exact Circuit.fixed_price _ v x (increase n y)
  | pair s =>
    change (rotate s).weighted v x y ≤ (58*n+51)*y
    rw [rotate_weight]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Pulse.cost s) 3)

private theorem one_reads (g : Circuit.Atom p n) (v x : ℕ) :
    (single g).weighted v x 0 = (Circuit.lowerOne g.widen).weighted v x 0 := by
  cases g with
  | plain op => exact bump_weight op v x 0
  | pair s => exact (rotate_weight s v x 0).trans (Nat.mul_zero _)

theorem stream_weight (xs : List (Circuit.Atom p n)) (v x y : ℕ) :
    (stream xs).weighted v x y ≤ (Circuit.emit xs).weighted v x ((58*n+51)*y) := by
  induction xs with
  | nil => exact increase n y
  | cons g xs ih => exact Nat.add_le_add (one_le g v x y) ih

theorem stream_reads (xs : List (Circuit.Atom p n)) (v x : ℕ) :
    (stream xs).weighted v x 0 = (Circuit.emit xs).weighted v x 0 := by
  induction xs with
  | nil => rfl
  | cons g xs ih => exact congrArg₂ Nat.add (one_reads g v x) ih

private theorem test_le (xs : List (Op p n)) (v x y : ℕ) :
    (block (xs.map Pulse.bump)).weighted v x y ≤
      (block xs).weighted v x ((58*n+51)*y) := by
  rw [block_weight]
  exact Circuit.fixed_price _ v x (increase n y)

theorem work (L : Circuit.SplitListing p n q) (t v x y : ℕ) :
    ((script L).compile t).program.weighted v x y ≤
      (L.script.compile t).program.weighted v x ((58*n+51)*y) := by
  rw [Assembly.Script.compile_cost,Assembly.Script.compile_cost]
  simp only [script,Circuit.SplitListing.script,List.length_ofFn,List.map_ofFn,Function.comp_def,
    Assembly.Cell.cost,cell,Circuit.SplitPiece.cell]
  refine Nat.add_le_add (Nat.add_le_add (stream_weight ..) (Nat.mul_le_mul_left _
    (Nat.add_le_add (Circuit.sum_mono _ _ ?_) (test_le ..)))) (Nat.mul_le_mul_left _ (increase n y))
  intro i
  exact Nat.add_le_add (Nat.add_le_add (stream_weight ..) (Nat.mul_le_mul_left _ (test_le ..)))
    (stream_weight ..)

theorem reads (L : Circuit.SplitListing p n q) (t v x : ℕ) :
    ((script L).compile t).program.weighted v x 0 =
      (L.script.compile t).program.weighted v x 0 := by
  rw [Assembly.Script.compile_cost,Assembly.Script.compile_cost]
  simp only [script,Circuit.SplitListing.script,List.length_ofFn,List.map_ofFn,Function.comp_def,
    Assembly.Cell.cost,cell,Circuit.SplitPiece.cell,
    block_weight (p:=p) (n:=n),stream_reads (p:=p) (n:=n)]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.MachineCode
