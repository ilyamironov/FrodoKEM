import StructExprTape

/-! Binary history writes. A record uses the offset from its blank encoding.
A single bit detects the two endpoints of the transposition. The middle
layer XORs the live payload only at those endpoints. The test is invariant
under this XOR, so a second test clears the flag even on a dirty record.
Every loop ranges over bits of a *single* record. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates QuantumSparseStorage.Reversible
open QuantumPuncture Structural.Control
open StructPort.Route (Layer)
open private QuantumSparseStorage.SlotGates.xorAt from SecurityProofs.Quantum.SparseSlotAccess
open Frodo Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {H : Type} {m b d : ℕ}

/-- The public wiring diagram describes literal tag/padding bits and
references to data bits. It has no entries indexed by payload values. -/
abbrev Format (m b : ℕ) := Fin b → Bool ⊕ Fin m
def render (f : Format m b) (x : Bits m) : Bits b := Sum.elim id x ∘ f

def pick {J : Type} (i : Bool ⊕ Fin m) : Expr (Fin m ⊕ J) :=
  Sum.elim Expr.bit (fun j => Expr.var (.inl j)) i

theorem pick_size {J : Type} (i : Bool ⊕ Fin m) : (pick (J:=J) i).size = 0 := by
  cases i <;> rfl

theorem pick_eval {J : Type} (i : Bool ⊕ Fin m) (x : Bits m) (z : J → Bool) :
    (pick i).eval (Sum.elim x z) = Sum.elim id x i := by cases i <;> rfl

def matchesWord (f : Format m b) : List (Fin b) → Expr (Fin m ⊕ Fin b)
  | [] => .bit true
  | i :: xs =>
    .lut (fun a c t => decide (a = c) && t) (.var (.inr i)) (pick (f i)) (matchesWord f xs)

theorem matches_size (f : Format m b) (xs : List (Fin b)) :
    (matchesWord f xs).size = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [matchesWord, Expr.size, pick_size, ih]

theorem matches_eval (f : Format m b) (x : Bits m) (y : Bits b) (xs : List (Fin b)) :
    (matchesWord f xs).eval (Sum.elim x y) = true ↔ ∀ i ∈ xs, y i = render f x i := by
  induction xs with
  | nil => simp [matchesWord, Expr.eval]
  | cons i xs ih => simp [matchesWord, Expr.eval, pick_eval, ih, render]

def flag (f : Format m b) (_ : Unit) : Expr (Fin m ⊕ Fin b) :=
  .lut (fun a c _ => a || c)
    (matchesWord (fun _ => .inl false) (List.finRange b))
    (matchesWord f (List.finRange b)) (.bit false)

def mask (f : Format m b) (i : Fin b) : Expr (Fin m ⊕ Unit) :=
  .lut (fun a c _ => a && c) (.var (.inr ())) (pick (f i)) (.bit false)

abbrev zero (b : ℕ) : Bits b := fun _ => false
def test (v y : Bits b) := decide (y = zero b ∨ y = v)

theorem flag_eval (f : Format m b) (x : Bits m) (y : Bits b) :
    (flag f ()).eval (Sum.elim x y) = test (render f x) y := by
  apply Bool.eq_iff_iff.mpr
  simp only [flag,Expr.eval,Bool.or_eq_true,matches_eval,test,decide_eq_true_eq,
    List.mem_finRange,forall_true_left]
  simp only [funext_iff,zero,render,Function.comp_apply,Sum.elim_inl,id_eq]

theorem flag_cost (f : Format m b) : layerCost (flag f) = 4*b+3 := by
  simp only [layerCost,Fintype.sum_unique,clean_cost,flag,Expr.size,matches_size,
    List.length_finRange]
  omega

theorem mask_cost (f : Format m b) : layerCost (mask f) = 3*b := by
  simp [layerCost,clean_cost,mask,Expr.size,pick_size,Nat.mul_comm]

theorem test_swap (v y : Bits b) : test v (Equiv.swap (zero b) v y) = test v y := by
  by_cases h : y = zero b
  · subst y; simp [test]
  by_cases h' : y = v
  · subst y; simp [test]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem update_swap (v y : Bits b) :
    (fun i => y i ^^ (test v y && v i)) = Equiv.swap (zero b) v y := by
  by_cases h : y = zero b
  · subst y; funext i; simp [test,zero]
  by_cases h' : y = v
  · subst y; funext i; simp [test,zero]
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  funext i; simp [test,h,h']

abbrev budget (b : ℕ) := 4*b+3
abbrev TempBits (b : ℕ) := Fin (3*budget b+2)
abbrev Pins (m b d : ℕ) := Fin m ⊕ (Fin d × Fin b) ⊕ Unit ⊕ TempBits b
abbrev span (m b d : ℕ) := m + (d*b + (1+(3*budget b+2)))

def pos (m b d : ℕ) : Pins m b d ≃ Fin (span m b d) :=
  ((Equiv.refl _).sumCongr
    ((finProdFinEquiv.sumCongr
      ((finOneEquiv.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def mark (f : Format m b) (i : Fin d) :
    Layer (flag f) (span m b d) (budget b) where
  src j := pos m b d (Sum.elim Sum.inl (fun l => .inr (.inl (i,l))) j)
  dst j := pos m b d (.inr (.inr (.inl j)))
  tmp j := pos m b d (.inr (.inr (.inr j)))
  apart := by rintro j (k|k) <;> simp
  away := by rintro (k|k) j <;> simp
  far := by simp
  inj := by simp [Function.Injective]
  bound := (flag_cost _).le

def applyMask (f : Format m b) (i : Fin d) :
    Layer (mask f) (span m b d) (budget b) where
  src j := pos m b d (Sum.elim Sum.inl (fun l => .inr (.inr (.inl l))) j)
  dst j := pos m b d (.inr (.inl (i,j)))
  tmp j := pos m b d (.inr (.inr (.inr j)))
  apart := by rintro j (k|k) <;> simp
  away := by rintro (k|k) j <;> simp
  far := by simp
  inj := by simp [Function.Injective]
  bound := by rw [mask_cost]; unfold budget; omega

def code (H : Type) (f : Format m b) (i : Fin d) :=
  (mark f i).emit H ++ (applyMask f i).emit H ++ (mark f i).emit H

def gateBound (b : ℕ) := 78*(11*b+6)

theorem budget_ok (H : Type) (f : Format m b) (i : Fin d) (w : ℕ) :
    (code H f i).length ≤ gateBound b ∧ cost w (code H f i) ≤ gateBound b := by
  have t := (mark f i).budget H w
  have u := (applyMask f i).budget H w
  rw [flag_cost] at t
  rw [mask_cost] at u
  simp only [code,List.length_append,cost_cat,gateBound]
  omega

theorem simple (H : Type) (f : Format m b) (i : Fin d) :
    ∀ g ∈ code H f i, StructExpr.simple g := by
  intro g h
  simp only [code,List.mem_append] at h
  rcases h with (h|h)|h
  · exact (mark f i).primitive H g h
  · exact (applyMask f i).primitive H g h
  · exact (mark f i).primitive H g h

def frame (r : H) (x : Bits m) (v : Fin d → Bits b) (a : Unit → Bool) :
    Core H (span m b d) :=
  (r, Sum.elim x (Sum.elim (fun i => v i.1 i.2) (Sum.elim a (fun _ => false))) ∘
    (pos m b d).symm)

theorem wire (r : H) (x : Bits m) (v : Fin d → Bits b) (a : Unit → Bool) (j : Pins m b d) :
    (frame r x v a).2 (pos m b d j) =
      Sum.elim x (Sum.elim (fun i => v i.1 i.2) (Sum.elim a (fun _ => false))) j := by
  simp [frame]

theorem put_flag (r : H) (x : Bits m) (v : Fin d → Bits b) (a : Unit → Bool)
    (i : Unit) (z : Bool) :
    ((frame r x v a).1,Physical.HeaderGate.put (frame r x v a).2
      (pos m b d (.inr (.inr (.inl i)))) z) =
      frame r x v (Function.update a i (a i ^^ z)) := by
  refine Prod.ext rfl ?_
  funext k
  obtain ⟨j,rfl⟩ := (pos m b d).surjective k
  rcases j with j | (j | (j | j))
  all_goals simp only [Physical.HeaderGate.put,Function.update_apply,wire,
    Equiv.apply_eq_iff_eq,Sum.elim_inl,Sum.elim_inr,Sum.inr.injEq,
    reduceCtorEq,ite_false]

theorem put_row (r : H) (x : Bits m) (v : Fin d → Bits b) (a : Unit → Bool)
    (i : Fin d) (y : Bits b) (j : Fin b) (z : Bool) :
    let E := fun t => frame r x (Function.update v i t) a
    ((E y).1,Physical.HeaderGate.put (E y).2 (pos m b d (.inr (.inl (i,j)))) z) =
      E (Function.update y j (y j ^^ z)) := by
  intro E
  refine Prod.ext rfl ?_
  funext k
  obtain ⟨l,rfl⟩ := (pos m b d).surjective k
  rcases l with l | (⟨h,t⟩ | (l | l))
  all_goals simp only [E,Physical.HeaderGate.put,Function.update_apply,wire,Equiv.apply_eq_iff_eq,Sum.elim_inl,
    Sum.elim_inr,Sum.inr.injEq,reduceCtorEq,ite_false]
  by_cases he : h = i
  · subst h; simp [Function.update_apply]
  · simp [he]

variable [Fintype H]

theorem mark_ok (f : Format m b) (i : Fin d) (r : H) (x : Bits m)
    (v : Fin d → Bits b) (a : Bool) (ψ : State (Core H (span m b d))) :
    chain ((mark f i).emit H) ψ (frame r x v (fun _ => a ^^ test (render f x) (v i))) =
      ψ (frame r x v (fun _ => a)) := by
  have h := (mark f i).action (Sum.elim x (v i)) (frame r x v)
    (by intro y; funext j; cases j <;> simp [mark,wire])
    (by intro y j; simp [mark,wire])
    (put_flag r x v) (fun _ => a) ψ
  rw [copied_eval] at h
  have eq : QuantumSparseStorage.SlotGates.xorAt (fun _ : Unit => a) (fun j => (flag f j).eval (Sum.elim x (v i))) =
      (fun _ => a ^^ test (render f x) (v i)) := by
    funext j; cases j; simp only [QuantumSparseStorage.SlotGates.xorAt,flag_eval]
  rw [eq] at h
  exact h

theorem mask_ok (f : Format m b) (i : Fin d) (r : H) (x : Bits m)
    (v : Fin d → Bits b) (ψ : State (Core H (span m b d))) :
    let z := test (render f x) (v i)
    let y := Equiv.swap (zero b) (render f x) (v i)
    chain ((applyMask f i).emit H) ψ (frame r x (Function.update v i y) (fun _ => z)) =
      ψ (frame r x v (fun _ => z)) := by
  intro z y
  have h := (applyMask f i).action (Sum.elim x (fun _ => z))
    (fun t => frame r x (Function.update v i t) (fun _ => z))
    (by intro t; funext j; cases j <;> simp [applyMask,wire])
    (by intro t j; simp [applyMask,wire])
    (put_row r x v (fun _ => z) i) (v i) ψ
  rw [copied_eval,Function.update_eq_self] at h
  have he : QuantumSparseStorage.SlotGates.xorAt (v i) (fun j => (mask f j).eval (Sum.elim x (fun _ => z))) = y := by
    simp only [mask,Expr.eval,Sum.elim_inr,pick_eval,z,y]
    exact update_swap (render f x) (v i)
  rw [he] at h
  exact h

theorem action (f : Format m b) (i : Fin d) (r : H) (x : Bits m)
    (v : Fin d → Bits b) (ψ : State (Core H (span m b d))) :
    let y := Equiv.swap (zero b) (render f x) (v i)
    chain (code H f i) ψ (frame r x (Function.update v i y) (fun _ => false)) =
      ψ (frame r x v (fun _ => false)) := by
  intro y
  have h₁ := mark_ok f i r x v false ψ
  have h₂ := mask_ok f i r x v (chain ((mark f i).emit H) ψ)
  have h₃ := mark_ok f i r x (Function.update v i y) (test (render f x) (v i))
    (chain ((mark f i).emit H ++ (applyMask f i).emit H) ψ)
  simp only [Function.update_self,y,test_swap,Bool.xor_self,Bool.false_xor] at h₁ h₃
  rw [code,chain_cat,LinearIsometryEquiv.trans_apply]
  refine h₃.trans ?_
  rw [chain_cat,LinearIsometryEquiv.trans_apply]
  exact h₂.trans h₁

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord
