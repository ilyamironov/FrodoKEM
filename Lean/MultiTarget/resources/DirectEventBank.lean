import UniformLocal
import MatHeaderStep

/-! A separate retained bank for each output vector. The first layer's
bank can be cleared after its suffix runs, since all programs preserve
their inputs and write only to the stated destinations. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {I O J A B H : Type} {n : ℕ}

def store (e : O ↪ Fin n) (x : Core H n) (y : O → Bool) : Core H n :=
  (x.1,Function.extend e y x.2)

theorem here (e : O ↪ Fin n) (x : Core H n) (y : O → Bool) (j : O) :
    (store e x y).2 (e j) = y j := e.injective.extend_apply _ _ _

theorem other (e : O ↪ Fin n) (x : Core H n) (y : O → Bool) (j : Fin n)
    (ne : ∀ i, e i ≠ j) : (store e x y).2 j = x.2 j :=
  Function.extend_apply' _ _ _ (not_exists.mpr ne)

theorem self (e : O ↪ Fin n) (x : Core H n) : store e x (x.2 ∘ e) = x := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    exact here e x _ i
  · exact other e x _ j (not_exists.mp h)

theorem put [DecidableEq O] (e : O ↪ Fin n) (x : Core H n) (y : O → Bool) (j : O) (d : Bool) :
    ((store e x y).1,Physical.HeaderGate.put (store e x y).2 (e j) d) =
      store e x (Function.update y j (y j ^^ d)) := by
  refine Prod.ext rfl ?_
  funext k
  change Physical.HeaderGate.put _ _ _ _ = _
  by_cases h : ∃ i, e i = k
  · obtain ⟨i,rfl⟩ := h
    simp only [Physical.HeaderGate.put,here,Function.update_apply,e.injective.eq_iff]
  · have ne := not_exists.mp h
    rw [other _ _ _ _ ne,Physical.HeaderGate.put,Function.update_of_ne (Ne.symm (ne j)),other _ _ _ _ ne]

theorem read_away (e : O ↪ Fin n) (f : I ↪ Fin n) (ne : ∀ j i, f i ≠ e j)
    (x : Core H n) (y : O → Bool) :
    (store e x y).2 ∘ f = x.2 ∘ f :=
  funext fun i => other e x y _ fun j => (ne j i).symm

theorem commute (e : O ↪ Fin n) (f : J ↪ Fin n) (ne : ∀ j i, f i ≠ e j)
    (x : Core H n) (y : O → Bool) (z : J → Bool) :
    store e (store f x z) y = store f (store e x y) z := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [here,other _ _ _ _ (ne i),here]
  · have h' := not_exists.mp h
    rw [other _ _ _ _ h']
    by_cases q : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := q
      rw [here,here]
    · have k := not_exists.mp q
      rw [other _ _ _ _ k,other _ _ _ _ k,other _ _ _ _ h']

def add (e : O ↪ Fin n) (x : Core H n) (y : O → Bool) : Core H n :=
  store e x (fun i => x.2 (e i) ^^ y i)

theorem clear_read (e : O ↪ Fin n) (x : Core H n) (y : O → Bool) (h : ∀ i, x.2 (e i) = false) :
    (add e x y).2 ∘ e = y := by
  funext i
  simp [add,here,h]

theorem add_commute (e : O ↪ Fin n) (f : J ↪ Fin n) (ne : ∀ j i, f i ≠ e j)
    (x : Core H n) (y : O → Bool) (z : J → Bool) :
    add e (add f x z) y = add f (add e x y) z := by
  unfold add
  simp only [fun i => other f x (fun k => x.2 (f k) ^^ z k) _ (ne i),
    fun i => other e x (fun k => x.2 (e k) ^^ y k) _ (fun j => (ne j i).symm)]
  exact commute _ _ ne _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
