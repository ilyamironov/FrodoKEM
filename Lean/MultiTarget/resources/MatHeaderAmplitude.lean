import MatHeaderLocal

/-! Compact header gates implement controls on an entire repartitioned
source frame at every amplitude in the clean workspace. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

open QuantumPuncture
variable {A : Type} [Fintype A] [Fintype H]
    (e : A ≃ H × Word a) (j : Scratch a k) (r : Word k)
    (free : clean j r)

def inject (z : Reg A n) := pack r (e z.1) z.2

theorem put_toggle (u v : A) (x : Word n) (i : Fin n) :
    (u, put x i (decide (u=v))) = Local.toggle i (fun z => decide (z.1=v)) (u,x) := by
  by_cases h : u = v <;> simp [Local.toggle,h,put,Local.flip]

include free in
theorem read_amplitude (v : A) (i : Fin n) (s : State (Reg A n))
    (t : State (Reg H ((a+n)+k)))
    (h : ∀ z, t (inject e r z) = s z) (z : Reg A n) :
    eval (get j (e v) i) t (inject e r z) = (Local.read v i).run s z := by
  rcases z with ⟨u,x⟩
  have step := get_run j r free (e u) (e v) (put x i (decide (e u=e v))) i
  rw [put_put,Bool.xor_self,put_off] at step
  change eval _ _ (pack r (e u) x) = _
  rewrite [step.pull t]
  have eq : decide (e u=e v) = decide (u=v) := decide_eq_decide.mpr e.injective.eq_iff
  rewrite [eq]
  have post := h (u, put x i (decide (u=v)))
  exact post.trans (congrArg (fun y => s y) (put_toggle u v x i))

theorem trans_twice {X : Type} [DecidableEq X] (x u v : X) (b : Bool) :
    trans (trans x u v b) u v b = x := by cases b <;> simp [trans]

theorem trans_map (u v t : A) (b : Bool) :
    trans (e u) (e v) (e t) b = e (trans u v t b) := by
  cases b with
  | false => rfl
  | true =>
    by_cases hv : u=v
    · subst u; simp [trans]
    by_cases ht : u=t
    · subst u; simp [trans]
    simp [trans,Equiv.swap_apply_of_ne_of_ne hv ht,
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne hv) (e.injective.ne ht)]

include free in
theorem swap_amplitude (v w : A) (i : Fin n) (s : State (Reg A n))
    (t : State (Reg H ((a+n)+k)))
    (h : ∀ z, t (inject e r z) = s z) (z : Reg A n) :
    eval (move j (e v) (e w) i) t (inject e r z) = (Local.swap v w i).run s z := by
  rcases z with ⟨u,x⟩
  have step := move_run j r free (trans (e u) (e v) (e w) (x i)) (e v) (e w) x i
  rw [trans_twice,trans_map] at step
  change eval _ _ (pack r (e u) x) = _
  rewrite [step.pull t]
  have eq : (trans u v w (x i), x) = Local.swapHeader v w i (u,x) := by
    by_cases z : x i = true <;> simp [trans,Local.swapHeader,z]
  exact (h (trans u v w (x i), x)).trans (congrArg (fun y => s y) eq)
end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
