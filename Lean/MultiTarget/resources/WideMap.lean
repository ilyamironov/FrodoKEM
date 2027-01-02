import MatHeaderLocal

/-! Renumber the template of a controlled exchange. Pin numbers may
coincide for inactive operands. This argument is about code generation
and needs no injectivity hypothesis. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {a n m k : ℕ} {H : Type}

def ren (f : Fin n → Fin m) : Atom H n → Atom H m
  | .cx i j => .cx (f i) (f j)
  | .ccx i j l => .ccx (f i) (f j) (f l)
  | .read v i => .read v (f i)
  | .swap u v i => .swap u v (f i)

variable (f : Fin n → Fin m)
theorem ren_check (H : Type) (e i t : Fin n) (b : Bool) :
    (check H e i t b).map (ren f) = check H (f e) (f i) (f t) b := by
  cases b <;> rfl

theorem ren_ladder (H : Type) (x y : Fin a → Fin n) (e t : Fin n) (b : Word a) :
    (ladder H x y e t b).map (ren f) = ladder H (f ∘ x) (f ∘ y) (f e) (f t) b := by
  induction a generalizing e with
  | zero => rfl
  | succ a ih =>
    rw [ladder,ladder,List.map_append,List.map_append,ren_check,ih]
    rfl

theorem ren_match (x y : Fin a → Fin n) (e t : Fin n) (v : H × Word a) :
    (matchFrame x y e t v).map (ren f) = matchFrame (f ∘ x) (f ∘ y) (f e) (f t) v := by
  rw [matchFrame,matchFrame,List.map_append,List.map_append,ren_ladder]
  rfl

theorem ren_fan (H : Type) (x : Fin a → Fin n) (e : Fin n) (u v : Word a) :
    (fan H x e u v).map (ren f) = fan H (f ∘ x) (f e) u v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [fan,fan,List.map_append,ih]
    split <;> rfl

def slide (r : Fin n → Fin m) (a k : ℕ) : Fin ((a+n)+k) → Fin ((a+m)+k) :=
  Fin.addCases (Fin.addCases (address m k) (fun i => work a k (r i))) (Fin.natAdd (a+m))

variable (r : Fin n → Fin m)

@[simp] theorem slide_address (a k : ℕ) (i : Fin a) :
    slide r a k (address n k i) = address m k i := by simp [slide,address]
@[simp] theorem slide_work (a k : ℕ) (i : Fin n) :
    slide r a k (work a k i) = work a k (r i) := by simp [slide,work]
@[simp] theorem slide_slot (j : Scratch a k) (i : Fin (a+3)) :
    slide r a k (slot n j i) = slot m j i := by simp [slide,slot]

theorem slide_get (j : Scratch a k) (v : H × Word a) (i : Fin n) :
    (get j v i).map (ren (slide r a k)) = get j v (r i) := by
  simp only [get,ren_match,Function.comp_def,slide_address,slide_work,slide_slot]

theorem slide_move (j : Scratch a k) (u v : H × Word a) (i : Fin n) :
    (move j u v i).map (ren (slide r a k)) = move j u v (r i) := by
  simp only [move,Pins.exchange,Pins.mark,slots,List.map_append,ren_match,ren_fan,
    Function.comp_def,slide_address,slide_work,slide_slot,List.map_cons,List.map_nil,ren]

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
