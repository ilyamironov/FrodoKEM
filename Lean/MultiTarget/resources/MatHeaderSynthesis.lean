import MatHeaderPulse
import MatHeaderTwoLevel
import UniformLocalInverse

/-! Use the same clean ancillas for all the rotations of a unitary.
The bound counts each header instruction and each controlled rotation
once. It grows quadratically in the dimension of the original space. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I H : Type} {n : ℕ}

open QuantumPuncture

theorem embed_injective (H : Type) (n : ℕ) :
    Function.Injective (embed (H:=H) (n:=n)) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  refine Prod.ext h₁ ?_
  funext j
  have hh := congrFun h₂ (address 2 (n+3) j)
  simpa [embed,form,pack,packed,address] using hh

variable [Fintype H]

def sequence : List (Step (Reg H n)) → Unitary (Reg H (width n))
  | [] => LinearIsometryEquiv.refl ℂ _
  | s::xs => (circuit s).trans (sequence xs)

def count : List (Step (Reg H n)) → ℕ
  | [] => 0
  | s::xs => 2 * (prep s.i s.j).length + 1 + count xs

theorem sequence_ok (xs : List (Step (Reg H n))) : Along embed (TwoLevel.run xs) (sequence xs) := by
  induction xs with
  | nil => exact fun _ _ h => h
  | cons s xs ih => exact (implements s).then_gate ih

theorem count_le (xs : List (Step (Reg H n))) : count xs ≤ (58*n+49)*xs.length := by
  induction xs with
  | nil => simp [count]
  | cons s xs ih =>
    rw [count,List.length_cons,Nat.mul_succ]
    have h := cost s
    omega

variable (U : Unitary (Reg H n))

theorem synthesis : Along embed U (sequence (TwoLevel.split U)) := by
  have h := sequence_ok (TwoLevel.split U)
  rw [split_ok] at h
  exact h

omit [Fintype H] in
private theorem along_column {I K : Type} [Fintype I] [Fintype K]
    [di : DecidableEq I] [dk : DecidableEq K] {e : I → K} {A : Unitary I} {B : Unitary K}
    (h : Along e A B) (inj : Function.Injective e) (x : I) :
    B (EuclideanSpace.single (e x) 1) =
      ∑ y, EuclideanSpace.single (e y) (A (EuclideanSpace.single x 1) y) := by
  rw [Subsingleton.elim di (Classical.typeDecidableEq I),Subsingleton.elim dk (Classical.typeDecidableEq K)]
  exact h.column inj x

theorem clean_column (x : Reg H n) :
    sequence (TwoLevel.split U) (EuclideanSpace.single (embed x) 1) =
      ∑ y, EuclideanSpace.single (embed y) (U (EuclideanSpace.single x 1) y) :=
  along_column (synthesis U) (embed_injective H n) x

theorem synthesis_cost :
    count (TwoLevel.split U) ≤ (58*n+49) * (Fintype.card (Reg H n) * Fintype.card (Reg H n)) :=
  (count_le _).trans (Nat.mul_le_mul_left _ (split_bound U))

/-- No extra inverse operations are needed for the preparation. -/
theorem reverse (xs : List (Atom H n)) : perm xs.reverse = (perm xs).symm := by
  have cat (a b : List (Atom H n)) : perm (a++b) = (perm a).trans (perm b) := by
    apply LinearIsometryEquiv.ext
    intro v
    induction a generalizing v with
    | nil => rfl
    | cons x a ih => exact ih (x.lower.run v)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have adj : x.lower.run = x.lower.run.symm := by
      rw [←Local.run_dagger,show x.lower.dagger = x.lower by cases x <;> rfl]
    rw [List.reverse_cons,cat,ih]
    change _ = (x.lower.run.trans (perm xs)).symm
    rewrite [LinearIsometryEquiv.symm_trans,←adj]
    rfl

theorem explicit_circuit (s : Step (Reg H n)) :
    let xs := prep s.i s.j
    circuit s = (perm xs).trans ((spin (renamed s).gate).trans (perm xs.reverse)) := by
  intro xs
  rw [reverse]
  rfl

/-- Charge each local gate by the bit implementation of the header.
The controlled one-qubit rotation has a separate charge. -/
def localCost (a : ℕ) (xs : List (Atom H n)) :=
  (xs.map fun x => x.lower.gates a).sum

omit [Fintype H] in
theorem local_bound (a : ℕ) (xs : List (Atom H n)) :
    localCost a xs ≤ xs.length * localRate a := by
  induction xs with
  | nil => simp [localCost]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Local.price a x.lower).1 ih

theorem bit_cost (a : ℕ) (s : Step (Reg H n)) :
    let xs := prep s.i s.j
    localCost a xs + localCost a xs.reverse ≤ (58*n+48) * localRate a := by
  intro xs
  refine (Nat.add_le_add (local_bound a xs) (local_bound a xs.reverse)).trans ?_
  rw [←Nat.add_mul,List.length_reverse,←two_mul]
  exact Nat.mul_le_mul_right _ (cost s)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
