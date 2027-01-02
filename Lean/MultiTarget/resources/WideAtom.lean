import MatHeaderAmplitude
/-! A header injection is enough when extra bit strings are treated
as unreachable. Surjectivity would force an unnecessary resizing. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide.Literal
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {a n k : ℕ}
open QuantumPuncture
variable {A H : Type} [Fintype A] [Fintype H]
    (e : A ↪ H × Word a) (j : Scratch a k) (r : Word k)
    (free : clean j r)

def inject (z : Reg A n) := pack r (e z.1) z.2

include free in
theorem read_amplitude (v : A) (i : Fin n) (s : State (Reg A n))
    (t : State (Reg H ((a+n)+k)))
    (h : ∀ z, t (inject e r z) = s z) (z : Reg A n) :
    eval (Physical.HeaderGate.get j (e v) i) t (inject e r z) = (Local.read v i).run s z := by
  rcases z with ⟨u,x⟩
  have step := get_run j r free (e u) (e v) (put x i (decide (e u=e v))) i
  rw [put_put,Bool.xor_self,put_off] at step
  change eval _ _ (pack r (e u) x) = _
  rewrite [step.pull t]
  have eq : decide (e u=e v) = decide (u=v) := decide_eq_decide.mpr e.injective.eq_iff
  rewrite [eq]
  have post := h (u, put x i (decide (u=v)))
  exact post.trans (congrArg (fun y => s y) (put_toggle u v x i))

omit [Fintype A] [Fintype H] in
theorem trans_map (u v t : A) (b : Bool) :
    trans (e u) (e v) (e t) b = e (trans u v t b) := by
  cases b with
  | false => rfl
  | true =>
    by_cases hv : u=v
    · subst u; simp [Physical.HeaderGate.trans]
    by_cases ht : u=t
    · subst u; simp [Physical.HeaderGate.trans]
    simp [Physical.HeaderGate.trans,Equiv.swap_apply_of_ne_of_ne hv ht,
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
    by_cases z : x i = true <;> simp [Physical.HeaderGate.trans,Local.swapHeader,z]
  exact (h (trans u v w (x i), x)).trans (congrArg (fun y => s y) eq)
end
end Frodo.Security.SeedOnly.UniformGate.Wide.Literal
