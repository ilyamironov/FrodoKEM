import MatPhysicalSize
import MatMachineCost

/-! # Combined sweep cost

Each test runs twice in a visit and each cell is visited twice. The
additive allowance includes the terminal identities on all streams
and the compiler's flag writes. Matrix setup is charged separately. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
open Frodo Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Fetch
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n w q : ℕ}

private theorem decompose {K : Type} [Fintype K] (P : Program p K) (v x y : ℕ) :
    P.weighted v x y = P.weighted v x 0 + P.weighted 0 0 1 * y := by
  induction P with
  | block a =>
    simp only [Program.weighted,Shared.Circuit.price,Shared.classicalWork]
    ring
  | lookup => simp [Program.weighted]
  | seq a b ha hb =>
    rw [Program.weighted,Program.weighted,Program.weighted,ha,hb]
    ring
  | inverse _ ih => exact ih

private theorem emit_length (xs : List (Atom p n)) :
    (emit xs).weighted 1 1 1 = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    have one : (lowerOne g.widen).weighted 1 1 1 = 1 := by
      cases g with
      | pair => rfl
      | plain op => cases op <;> rfl
    change (lowerOne g.widen).weighted 1 1 1 + (emit xs).weighted 1 1 1 = _
    rw [one,ih,List.length_cons,Nat.add_comm 1]

private theorem block_length (xs : List (Op p n)) :
    (block xs).weighted 1 1 1 = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    have one : g.lower.weighted 1 1 1 = 1 := by cases g <;> rfl
    rw [block,Program.weighted,one,ih,List.length_cons,Nat.add_comm 1]

private theorem total (f : Fin q → ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.ofFn_succ,List.sum_cons,ih,Fin.sum_univ_succ]

theorem sweep_leaves (L : SplitListing p n q) (t : ℕ) :
    (L.script.compile t).program.leaves ≤ 4*L.size + 10*q + 7 := by
  rw [Program.leaves,Assembly.Script.compile_cost]
  simp only [SplitListing.script,SplitListing.size,List.map_ofFn,Function.comp_def,total,
    Assembly.Cell.cost,SplitPiece.cell,List.length_ofFn,emit_length (p:=p) (n:=n),
    block_length (p:=p) (n:=n)]
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    show (L.cells i).before.length + 1 + 2*((L.cells i).test.length+1) +
      ((L.cells i).after.length + 1) ≤
        2*((L.cells i).before.length + (L.cells i).test.length + (L.cells i).after.length) + 4
      by omega)
  conv_rhs at le => rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  omega

theorem machine_work (e : Fin a ≃ Fetch.Location p)
    (V : Loader.Mem p → LocalPlan (Register p (w+1)) q) (t v x y : ℕ) :
    ((MachineCode.script (expand (listing (w:=w) e V))).compile t).program.weighted v x y ≤
      privateReads p * v + expansionReads p * x +
        (4*listingBound p a w q + 10*q + 7)*((58*dim a w+51)*y) := by
  refine (MachineCode.work _ t v x y).trans ?_
  rw [decompose]
  have prev := listing_reads (w:=w) e V t v x
  unfold split_script at prev
  rw [prev]
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  refine (Program.weighted_le _ (Nat.zero_le _) (Nat.zero_le _) le_rfl).trans ?_
  refine (sweep_leaves _ _).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (listing_size (w:=w) e V)) _) _

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
