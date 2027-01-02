import MatHeaderLadder

/-! Exchange two complete frame values using one compact-header
transposition and a CNOT bank on the differing spill bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

def fan (H : Type) : {a : ℕ} → (Fin a → Fin n) → Fin n → Word a → Word a → List (Atom H n)
  | 0, _, _, _, _ => []
  | _m+1, f, e, u, v =>
    (if u 0 = v 0 then [] else [.cx e (f 0)]) ++
    fan H (f ∘ Fin.succ) e (u ∘ Fin.succ) (v ∘ Fin.succ)

theorem fan_size (H : Type) (f : Fin a → Fin n) (e : Fin n) (u v : Word a) :
    (fan H f e u v).length ≤ a := by
  induction a with
  | zero => simp [fan]
  | succ a ih =>
    have := ih (f ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
    rw [fan,List.length_append]
    split <;> simp only [List.length_nil,List.length_singleton] <;> omega

variable [DecidableEq H]

theorem fan_run (h : H) (f : Fin a → Fin n) (e : Fin n) (u v : Word a) (x y : Word n)
    (inj : Function.Injective f) (free : ∀ j, e ≠ f j)
    (change : ∀ j, y (f j) = (x (f j) ^^ (x e && decide (u j ≠ v j))))
    (same : ∀ i, (∀ j, i ≠ f j) → y i = x i) :
    Runs (fan H f e u v) (h,x) (h,y) := by
  induction a generalizing x with
  | zero =>
    have eq : y = x := funext (fun i => same i (fun j => Fin.elim0 j))
    rw [eq]; rfl
  | succ a ih =>
    let b := x e && decide (u 0 ≠ v 0)
    let z := put x (f 0) b
    have start : Runs (if u 0 = v 0 then [] else [.cx e (f 0)]) (h,x) (h,z) := by
      split
      · rename_i eq
        simpa [z,b,eq] using stay (h,x)
      · rename_i ne
        simpa [z,b,ne] using cx h x (free 0)
    rw [fan]
    apply start.join
    refine ih _ _ _ z (inj.comp (Fin.succ_injective _)) (fun j => free j.succ) ?_ ?_
    · intro j
      change y (f j.succ) = (z (f j.succ) ^^ (z e && decide (u j.succ ≠ v j.succ)))
      have ne : f j.succ ≠ f 0 := fun a => Fin.succ_ne_zero _ (inj a)
      unfold z
      rw [other _ _ ne,other _ _ (free _),change]
    · intro i off
      by_cases eq : i = f 0
      · subst i
        rw [change]
        exact (put_here _ _ _).symm
      exact (same i (fun j => Fin.cases eq (fun l => off l) j)).trans (other _ _ eq).symm

def outside (f : Fin a → Fin n) (i : Fin n) := ∀ j, i ≠ f j

def flags {X : Type} [DecidableEq X] (s u v : X) := decide (s=u) ^^ decide (s=v)

def trans {X : Type} [DecidableEq X] (s u v : X) (b : Bool) :=
  if b then Equiv.swap u v s else s

theorem flags_after {X : Type} [DecidableEq X] (s u v : X) (b : Bool) :
    flags (trans s u v b) u v = flags s u v := by
  cases b
  · rfl
  by_cases l : s = u
  · subst s
    by_cases eq : u = v
    · subst u; simp [trans,flags]
    simp [flags,trans,eq,Ne.symm eq]
  by_cases r : s = v
  · subst s
    simp [flags,trans,l,Ne.symm l]
  simp [trans,Equiv.swap_apply_of_ne_of_ne l r]

theorem split_trans (s u v : H × Word a) (b : Bool) :
    let f := b && flags s u v
    let w := trans s u v b
    w.1 = trans s.1 u.1 v.1 f ∧
    ∀ i, w.2 i = (s.2 i ^^ (f && decide (u.2 i ≠ v.2 i))) := by
  cases b
  · simp [trans]
  by_cases eq : u = v
  · subst v; simp [trans,flags]
  by_cases l : s = u
  · subst s
    simp only [flags,trans,eq,decide_false,decide_true,Bool.true_and, Bool.xor_false,
      ite_true,Equiv.swap_apply_left,true_and]
    intro i
    cases u.2 i <;> cases v.2 i <;> decide
  by_cases r : s = v
  · subst s
    simp only [flags,trans,l,decide_false,decide_true,Bool.true_and, Bool.false_xor,
      ite_true,Equiv.swap_apply_right,true_and]
    intro i
    cases u.2 i <;> cases v.2 i <;> decide
  simp [trans,flags,l,r,Equiv.swap_apply_of_ne_of_ne l r]

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
