import StructReadout

/-! Select the operation on one column without traversing the other
arms of a history fork. A save can change the next record. All records
that were consulted to reach it are preserved. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control.Structural
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k d : ℕ}

set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

/-- A single path ends in at most one instruction. The recursive case
only takes a projection of the current input label. -/
def select (z : Y) : {n : ℕ} → Inst I Y n → Space I Y n → Unitary (Space I Y n)
  | _, .nop, _ => LinearIsometryEquiv.refl ℂ _
  | r, .work u, _ => liftGate Y u r
  | r+1, .save f, _ => record z f r
  | r+1, .fork a, x =>
    let v := select z (a x.1) x.2
    act (B:=Space I Y r) (fun _ : Y => v)

private theorem row_one (x : Y × I) (y : Y) :
    row (EuclideanSpace.single x 1) y =
      if y = x.1 then EuclideanSpace.single x.2 1 else 0 := by
  obtain ⟨a,i⟩ := x
  ext j
  by_cases h : y = a <;> simp [row,h]

private theorem choose_arm (V : Y → Unitary I) (U : Unitary I) (x : Y × I)
    (h : U (EuclideanSpace.single x.2 1) = V x.1 (EuclideanSpace.single x.2 1)) :
    act (fun _ : Y => U) (EuclideanSpace.single x 1) =
    act V (EuclideanSpace.single x 1) := by
  ext ⟨y,j⟩
  change U (row (EuclideanSpace.single x 1) y) j = V y (row (EuclideanSpace.single x 1) y) j
  rw [row_one]
  by_cases eq : y = x.1
  · rw [eq,ite_eq_left (Eq.refl x.1),h]
  · rw [ite_eq_right eq,map_zero,map_zero]

theorem select_eq (z : Y) (g : Inst I Y n) (x : Space I Y n) :
    select z g x (EuclideanSpace.single x 1) = g.eval z (EuclideanSpace.single x 1) := by
  induction g with
  | nop | work | save => rfl
  | @fork r a ih =>
    rw [select, Inst.eval]
    exact choose_arm (fun y => (a y).eval z) _ x (ih x.1 x.2)

/-- Count path operations with each descent costing one step, including
gates and probes traversed before reaching the requested tick. -/
def visits : Tree I J M Y H msg → (n : ℕ) → ℕ → Space I Y n → ℕ
  | _, _, 0, _ => 1
  | .gate _ t, n, i+1, x | .probe _ _ _ t, n, i+1, x => visits t n i x + 1
  | .split _ a, n+1, i+1, x => visits (a x.1) n i x.2 + 1
  | .split _ _, 0, _+1, _ | .done _, _, _+1, _ => 1

theorem visits_le (t : Tree I J M Y H msg) (i : ℕ) (x : Space I Y n) :
    visits t n i x ≤ i+1 := by
  induction i generalizing n t with
  | zero => rw [visits]
  | succ i ih =>
    cases t with
    | done => rw [visits]; exact Nat.succ_le_succ (Nat.zero_le _)
    | gate _ _ | probe _ _ _ _ => rw [visits]; exact Nat.succ_le_succ (ih _ _)
    | split f a =>
      cases n with
      | zero => rw [visits]; exact Nat.succ_le_succ (Nat.zero_le _)
      | succ n => rw [visits]; exact Nat.succ_le_succ (ih (a x.1) (n:=n) x.2)
end
end Frodo.Security.QuantumPuncture.Rewind.Control.Structural
