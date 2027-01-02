import PresentMask

/-! Two zero tests mark the two endpoints of a transposition.
    The middle controlled XOR exchanges those endpoints, and a second
    pass clears the flag even though the address may have changed. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open scoped Classical
noncomputable section

def blank (m : ℕ) : Bits m := fun _ => false

variable {m : ℕ}

def tick (s : Bits m × Bool) : Bits m × Bool :=
  (s.1, s.2 ^^ decide (∀ k, s.1 k = false))

def shift (ctrl : Bool) (d : Bits m) (s : Bits m × Bool) : Bits m × Bool :=
  (fun k => s.1 k ^^ (d k && (if ctrl then s.2 else true)), s.2)

def side (d : Bits m) (s : Bits m × Bool) : Bits m × Bool :=
  tick (shift false d (tick s))

theorem side_involutive (d : Bits m) : Function.Involutive (side d) := by
  have a (s : Bits m × Bool) : tick (tick s) = s := by
    have cancel : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
    exact Prod.ext rfl (cancel s.2 (decide (∀ k, s.1 k = false)))
  have b (s : Bits m × Bool) : shift false d (shift false d s) = s := by
    simp [shift]
  intro s
  rw [side,side,a,b,a]

private theorem side_clean (d x : Bits m) :
    side d (x,false) =
      ((fun k => x k ^^ d k), decide (x = blank m) ^^ decide (x = d)) := by
  have z : (∀ k, x k = false) ↔ x = blank m :=
    ⟨fun h => funext h,fun h => fun k => congrFun h k⟩
  have eq : (∀ k, (x k ^^ d k) = false) ↔ x = d := by
    simp only [show ∀ a b : Bool, (a ^^ b) = false ↔ a = b by decide,funext_iff]
  simp only [side,tick,shift,Bool.false_xor,Bool.false_eq_true,ite_false,Bool.and_true,z,eq]

theorem side_swap (d x : Bits m) :
    side d (shift true d (side d (x,false))) = (Equiv.swap (blank m) d x,false) := by
  suffices middle :
      shift true d (side d (x,false)) = side d (Equiv.swap (blank m) d x,false) by
    rw [middle,side_involutive d]
  by_cases same : d = blank m
  · subst d
    simp [shift,blank]
  rw [side_clean,side_clean]
  by_cases left : x = blank m
  · subst x
    rw [Equiv.swap_apply_left]
    simp [shift,same,Ne.symm same,show ∀ k, blank m k = false from fun _ => rfl]
  by_cases right : x = d
  · subst x
    rw [Equiv.swap_apply_right]
    simp [shift,same,Ne.symm same,show ∀ k, blank m k = false from fun _ => rfl]
  rw [Equiv.swap_apply_of_ne_of_ne left right]
  simp [shift,left,right]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
