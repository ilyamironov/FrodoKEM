import StructControlWire
import SparseCircuit
import MatHeaderLocal

/-! The controlled Walsh layer of one compressed seed cell.  The views
allow any injective selection of payload wires among other live wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
open QuantumPuncture QuantumSparseHadamard Structural.Control
open scoped Classical
open private Source.Translate.wire_formula from UniformTranslate
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 5500
variable {H : Type} {n b : ℕ}

def digits : {b : ℕ} → Word b → Bits b
  | 0, _ => Fin.elim0
  | _+1, (x,y) => Fin.cases x (digits y)

@[simp] theorem digits_zero (b : ℕ) : digits (zero b) = fun _ => false := by
  induction b with
  | zero => exact Subsingleton.elim _ _
  | succ b ih =>
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k; exact congrFun ih k

theorem digits_inj (b : ℕ) : Function.Injective (@digits b) := by
  induction b with
  | zero => exact fun _ _ _ => Subsingleton.elim (α:=Unit) _ _
  | succ b ih =>
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    exact Prod.ext (congrFun h 0) (ih (funext fun k => congrFun h k.succ))

def layerOps (H : Type) (en : Fin n) : {b : ℕ} → (Fin b → Fin n) → List (Local H n)
  | 0, _ => []
  | _+1, f => layerOps H en (f ∘ Fin.succ) ++ controlledH en (f 0)

theorem layer_length (en : Fin n) (f : Fin b → Fin n) :
    (layerOps H en f).length = 15*b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [layerOps,List.length_append,ih,Nat.mul_succ]
    rfl

structure Line (f : Fin b → Fin n) (E : Word b → Core H n) : Prop where
  get : ∀ y i, (E y).2 (f i) = digits y i
  same : ∀ x y i, (∀ j, i ≠ f j) → (E x).2 i = (E y).2 i
  hdr : ∀ x y, (E x).1 = (E y).1

theorem Line.tail {f : Fin (b+1) → Fin n} {E : Word (b+1) → Core H n}
    (ok : Line f E) (x : Bool) : Line (f ∘ Fin.succ) (fun y => E (x,y)) where
  get y i := ok.get _ i.succ
  same u v i ne := by
    by_cases eq : i = f 0
    · erw [eq,ok.get,ok.get];rfl
    exact ok.same _ _ _ (fun k => Fin.cases eq ne k)
  hdr u v := ok.hdr _ _

theorem Line.change {f : Fin (b+1) → Fin n} {E : Word (b+1) → Core H n}
    (ok : Line f E) (x t : Bool) (u : Word b) :
    ((E (x,u)).1,Function.update (E (x,u)).2 (f 0) t) = E (t,u) := by
  refine Prod.ext (ok.hdr _ _) ?_
  funext i
  dsimp only
  by_cases e : i = f 0
  · subst i; erw [Function.update_self,ok.get];rfl
  erw [Function.update_of_ne e]
  by_cases on : ∃ k, i = f k
  · obtain ⟨k,rfl⟩ := on
    erw [ok.get,ok.get]
    revert e
    refine Fin.cases ?_ ?_ k
    · intro h; exact False.elim (h rfl)
    · intro l _; rfl
  exact ok.same _ _ _ (not_exists.mp on)

variable [Fintype H]

theorem layer_off (en : Fin n) (f : Fin b → Fin n) (off : ∀ i, en ≠ f i)
    (z : Core H n) (hz : z.2 en = false) (s : State (Core H n)) :
    chain (layerOps H en f) s z = s z := by
  induction b with
  | zero => rfl
  | succ b ih =>
    erw [layerOps,chain_cat,LinearIsometryEquiv.trans_apply,controlledH_apply _ _ (off _),hz]
    exact ih _ (fun j => off j.succ)

theorem layer_on (en : Fin n) (f : Fin b → Fin n) (off : ∀ i, en ≠ f i)
    (E : Word b → Core H n) (ok : Line f E) (on : ∀ j, (E j).2 en = true)
    (s : State (Core H n)) (j : Word b) :
    chain (layerOps H en f) s (E j) = (tensor b).eval (fun i => s (E i)) j := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rcases j with ⟨x,u⟩
    erw [layerOps,chain_cat,LinearIsometryEquiv.trans_apply,controlledH_apply _ _ (off _),
      ite_eq_left (on _),Local.run,Source.Translate.wire_formula,ok.get]
    have sub (t : Bool) :
        chain (layerOps H en (f ∘ Fin.succ)) s ((E (x,u)).1,Function.update (E (x,u)).2 (f 0) t) =
          (tensor b).eval (fun i => s (E (t,i))) u := by
      erw [ok.change]
      exact ih _ (fun k => off k.succ) _ (ok.tail t) (fun _ => on _) _
    have hadq (s : State Bool) (t : Bool) : Local.hadOne s t = c*(if t then s false - s true else s false + s true) := rfl
    cases x <;>
      simp only [hadq,sub,tensor,
        TensorCircuit.eval,sub_eq_add_neg] <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
