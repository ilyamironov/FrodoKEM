import MatHeaderBank

/-! XOR the characteristic function of a finite set into one qubit.
No enumeration order is required, but the enumeration must be duplicate-free. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
variable {H : Type} {n : ℕ}

def record (x : Reg H n) (b : Bool) :=
  pack (fun _ : Fin (n+3) => false) x (fun _ : Fin 1 => b)

def scan (ys : List (Reg H n)) : List (Atom H (n+1+(n+3))) :=
  ys.flatMap fun y => get (Function.Embedding.refl _) y (0 : Fin 1)

theorem scan_bound (ys : List (Reg H n)) : (scan ys).length ≤ (4*n+3)*ys.length := by
  induction ys with
  | nil => simp [scan]
  | cons y ys ih =>
    change (_ ++ scan ys).length ≤ _
    rw [List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (get_bound ..)

variable [DecidableEq H]
theorem record_step (x y : Reg H n) (b : Bool) :
    Runs (get (Function.Embedding.refl _) y (0 : Fin 1))
      (record x b) (record x (b ^^ decide (x = y))) := by
  have hh := get_run (Function.Embedding.refl _) (fun _ => false)
    (fun _ => rfl) x y (fun _ : Fin 1 => b) 0
  have eq : put (fun _ : Fin 1 => b) 0 (decide (x = y)) =
      fun _ => b ^^ decide (x = y) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1),put_here]
  rw [eq] at hh
  exact hh

theorem scan_run (ys : List (Reg H n)) (nd : ys.Nodup) (x : Reg H n) (b : Bool) :
    Runs (scan ys) (record x b) (record x (b ^^ decide (x ∈ ys))) := by
  induction ys generalizing b with
  | nil => simpa [scan] using stay (record x b)
  | cons y ys ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have h := (record_step x y b).join (ih nd _)
    have hxor : ((b ^^ decide (x = y)) ^^ decide (x ∈ ys)) = (b ^^ decide (x ∈ y::ys)) := by
      by_cases e : x = y
      · subst x; simp [fresh]
      · simp [e]
    rw [hxor] at h
    exact h
end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
