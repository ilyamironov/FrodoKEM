import MatHeaderBank
import UniformLocal

/-! Exact action of the emitted work gates on arbitrary amplitudes. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 58000
variable {H : Type} {a n k w : ℕ}

open QuantumPuncture

def Atom.lower : Atom H n → Local H n
  | .cx i j => .cx i j
  | .ccx i j k => .ccx i j k
  | .read v i => .read v i
  | .swap v w i => .swap v w i

variable [Fintype H]

theorem toggle_put (h : H) (x : Word n) (t : Fin n) (p : Reg H n → Bool)
    (inv : ∀ y z, p (y,Local.flip t z) = p (y,z)) (ψ : State (Reg H n)) :
    Local.toggleGate t p inv ψ (h,put x t (p (h,x))) = ψ (h,x) := by
  change ψ (Local.toggle t p (h,put x t (p (h,x)))) = ψ (h,x)
  have on : put x t true = Local.flip t x := by simp [put,Local.flip]
  cases hx : p (h,x) <;> simp [on,Local.toggle,inv,hx]

theorem atom_pull (de : DecidableEq H) (g : Atom H n) (x : Reg H n) (ψ : State (Reg H n)) :
    g.lower.run ψ (@act H n de g x) = ψ x := by
  rewrite [Subsingleton.elim de (Classical.typeDecidableEq H)]
  clear de
  rcases x with ⟨h,x⟩
  cases g with
  | cx i j =>
    by_cases e : i ≠ j
    · rewrite [Atom.lower,Local.run,dite_eq_left e,act,ite_eq_left e]
      exact toggle_put h x j (fun v => v.2 i) _ _
    rewrite [Atom.lower,Local.run,dite_eq_right e,act,ite_eq_right e]; rfl
  | ccx i j k =>
    by_cases e : i ≠ k ∧ j ≠ k ∧ i ≠ j
    · rewrite [Atom.lower,Local.run,dite_eq_left e,act,ite_eq_left e]
      exact toggle_put h x k (fun v => v.2 i && v.2 j) _ _
    rewrite [Atom.lower,Local.run,dite_eq_right e,act,ite_eq_right e]; rfl
  | read v i =>
    rewrite [Atom.lower,Local.run,act]
    exact toggle_put h x i (fun y => decide (y.1 = v)) _ _
  | swap v w i =>
    change ψ (Local.swapHeader v w i ((if x i then Equiv.swap v w h else h),x)) = _
    by_cases hv : x i = true <;> simp [Local.swapHeader,hv]

def eval (l : List (Atom H n)) (ψ : State (Reg H n)) :=
  l.foldl (fun t g => g.lower.run t) ψ

theorem pull [DecidableEq H] (l : List (Atom H n)) (x : Reg H n) (ψ : State (Reg H n)) :
    eval l ψ (run l x) = ψ x := by
  induction l generalizing x ψ with
  | nil => rfl
  | cons g gs ih => exact (ih (act g x) (g.lower.run ψ)).trans (atom_pull _ g x ψ)

theorem Runs.pull [DecidableEq H] {l : List (Atom H n)} {x y : Reg H n}
    (ok : Runs l x y) (ψ : State (Reg H n)) : eval l ψ y = ψ x := by
  unfold Runs at ok
  rw [←ok,HeaderGate.pull]

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
