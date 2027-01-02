import MatHeaderBank

/-! The spill tests and exchanges depend only on the profile. Embed a
single work cell, its address bits, and its scratch cells into the actual
register bank. The order of all forward and inverse gates is preserved. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
noncomputable section
set_option maxHeartbeats 500000
variable {H : Type} {a n m k : ℕ}

def remap (f : Fin n → Fin m) : Atom H n → Atom H m
  | .cx i t => .cx (f i) (f t)
  | .ccx i j t => .ccx (f i) (f j) (f t)
  | .read v t => .read v (f t)
  | .swap v w i => .swap v w (f i)

theorem remap_check (H : Type) (r : Fin n → Fin m) (i j l : Fin n) (b : Bool) :
    (check H i j l b).map (remap r) = check H (r i) (r j) (r l) b := by
  cases b <;> rfl

theorem remap_ladder (H : Type) (r : Fin n → Fin m)
    (f g : Fin a → Fin n) (e t : Fin n) (y : Word a) :
    (ladder H f g e t y).map (remap r) = ladder H (r ∘ f) (r ∘ g) (r e) (r t) y := by
  induction a generalizing e with
  | zero => rfl
  | succ a ih =>
    rw [ladder,ladder,List.map_append,List.map_append,remap_check,ih]
    rfl

theorem remap_match (r : Fin n → Fin m) (f g : Fin a → Fin n) (e t : Fin n)
    (v : H × Word a) :
    (matchFrame f g e t v).map (remap r) =
      matchFrame (r ∘ f) (r ∘ g) (r e) (r t) v := by
  rw [matchFrame,matchFrame,List.map_append,List.map_append,remap_ladder]
  rfl

theorem remap_fan (H : Type) (r : Fin n → Fin m)
    (f : Fin a → Fin n) (e : Fin n) (u v : Word a) :
    (fan H f e u v).map (remap r) = fan H (r ∘ f) (r e) u v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [fan,fan,List.map_append,ih]
    split <;> rfl

abbrev pinsWidth (a : ℕ) := (a+1)+(a+3)
def canonicalScratch (a : ℕ) : Scratch a (a+3) := Function.Embedding.refl _
def pin (j : Scratch a k) (i : Fin n) : Fin (pinsWidth a) → Fin ((a+n)+k) :=
  Fin.addCases (Fin.addCases (address n k) (fun _ : Fin 1 => work a k i)) (slot n j)

theorem pin_address (j : Scratch a k) (i : Fin n) :
    pin j i ∘ address (a:=a) 1 (a+3) = address n k := by
  funext x
  simp [pin,address]

theorem pin_work (j : Scratch a k) (i : Fin n) :
    pin j i (work a (a+3) (0 : Fin 1)) = work a k i := by
  simp [pin,work]

theorem pin_slot (j : Scratch a k) (i : Fin n) (x : Fin (a+3)) :
    pin j i (slot 1 (canonicalScratch a) x) = slot n j x := by
  simp [pin,slot,canonicalScratch]

theorem pin_levels (j : Scratch a k) (i : Fin n) :
    pin j i ∘ (slot 1 (canonicalScratch a) ∘ level) = slot n j ∘ level := by
  funext x
  exact pin_slot j i (level x)

theorem pin_get (j : Scratch a k) (i : Fin n) (v : H × Word a) :
    (get (canonicalScratch a) v (0 : Fin 1)).map (remap (pin j i)) = get j v i := by
  rw [get,get,remap_match,pin_address,pin_levels,pin_slot,pin_work]

theorem pin_move (j : Scratch a k) (i : Fin n) (u v : H × Word a) :
    (move (canonicalScratch a) u v (0 : Fin 1)).map (remap (pin j i)) = move j u v i := by
  simp only [move,Pins.exchange,Pins.mark,slots,List.map_append,remap_match,remap_fan,
    pin_address,pin_levels,pin_slot,pin_work,List.map_cons,List.map_nil,remap]

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
