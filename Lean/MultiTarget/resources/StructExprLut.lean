import StructControlTape
import MatHeaderLocal
import SecurityProofs.Quantum.SparseToffoli

/-! Lower the five-pin truth-table circuit to the finite gate alphabet.
The fifth pin can hold arbitrary old data. The scratch pin is restored. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructExpr
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {H I : Type} {n : ℕ}


def gate (H : Type) (m : Pin → Fin n) : Primitive → Local H n
  | .x t => .x (m t)
  | .cnot i t => .cx (m i) (m t)
  | .toffoli i j t => .ccx (m i) (m j) (m t)

def valid : Primitive → Prop
  | .x _ => True
  | .cnot i t => i ≠ t
  | .toffoli i j t => i ≠ t ∧ j ≠ t ∧ i ≠ j

theorem valid_compile (f : Bool → Bool → Bool → Bool) :
    ∀ g ∈ QuantumSparseStorage.Reversible.compile f, valid g := by
  intro g h
  obtain ⟨⟨a,b,c⟩,_,e⟩ := List.mem_flatMap.mp h
  unfold assignment at e
  dsimp only at e
  split at e
  · have z : ∀ u ∈ term (a,b,c), valid u := by
      cases a <;> cases b <;> cases c <;> simp [term,mask,valid]
    exact z g e
  · simp at e

variable (m : Pin → Fin n)
def load (x : Word n) (r : Pin → Bool) : Word n :=
  fun i => if h : ∃ j, m j = i then r h.choose else x i

variable {m}
theorem onPin (hm : Function.Injective m) (x : Word n) (r : Pin → Bool) (j : Pin) :
    load m x r (m j) = r j := by
  have h : ∃ pin, m pin = m j := ⟨j,rfl⟩
  rw [load,dite_eq_left h,hm h.choose_spec]

theorem upd (hm : Function.Injective m) (x : Word n) (r : Pin → Bool) (j : Pin) (b : Bool) :
    load m x (Function.update r j (r j ^^ b)) = put (load m x r) (m j) b := by
  funext i
  by_cases h : ∃ pin, m pin = i
  · obtain ⟨pin,rfl⟩ := h
    by_cases eq : pin = j
    · subst pin; rw [put_here,onPin hm,onPin hm,Function.update_self]
    · rw [other _ _ (hm.ne eq),onPin hm,onPin hm,Function.update_of_ne eq]
  · rw [other _ _ (show i ≠ m j from fun e => h ⟨j,e.symm⟩)]
    simp [load,h]

theorem start (m : Pin → Fin n) (x : Word n) : load m x (x ∘ m) = x := by
  funext i
  unfold load
  split
  next h => exact congrArg x h.choose_spec
  · rfl

variable [Fintype H]
def Goes (gs : List (Local H n)) (x y : Word n) :=
  ∀ (h : H) (s : State (Core H n)), chain gs s (h,y) = s (h,x)

theorem Goes.cat {gs ls : List (Local H n)} {x y z : Word n} (a : Goes gs x y) (b : Goes ls y z) :
    Goes (gs ++ ls) x z := by
  intro h s
  rw [chain_cat,LinearIsometryEquiv.trans_apply,b h,a h]

theorem Goes.rev {gs : List (Local H n)} {x y : Word n} (a : Goes gs x y) :
    Goes (undo gs) y x := by
  intro h s
  rw [chain_undo]
  have eq := a h ((chain gs).symm s)
  rw [LinearIsometryEquiv.apply_symm_apply] at eq
  exact eq.symm

theorem flip (H : Type) [Fintype H] (x : Word n) (t : Fin n) :
    Goes ([.x t] : List (Local H n)) x (put x t true) := by
  intro h s
  exact toggle_put h x t (fun _ => true) (by intros;rfl) s

theorem copy (H : Type) [Fintype H] (x : Word n) {i t : Fin n} (d : i ≠ t) :
    Goes ([.cx i t] : List (Local H n)) x (put x t (x i)) := by
  intro h s
  change (Local.cx i t).run s _ = _
  rw [Local.run,dite_eq_left d]
  exact toggle_put h x t (fun v => v.2 i) _ s

theorem primitive (H : Type) [Fintype H] (hm : Function.Injective m) (x : Word n)
    (r : Pin → Bool) (g : Primitive) (v : valid g) :
    Goes [gate H m g] (load m x r) (load m x (g.eval r)) := by
  cases g with
  | x t =>
    rw [Primitive.eval,←Bool.xor_true,upd hm]
    exact flip H _ _
  | cnot i t =>
    rw [Primitive.eval,upd hm,←onPin hm x r i]
    exact copy H _ (hm.ne v)
  | toffoli i j t =>
    change i ≠ t ∧ j ≠ t ∧ i ≠ j at v
    have d := And.intro (hm.ne v.1) (And.intro (hm.ne v.2.1) (hm.ne v.2.2))
    rw [Primitive.eval,upd hm,←onPin hm x r i,←onPin hm x r j]
    intro h s
    change (Local.ccx (m i) (m j) (m t)).run s _ = _
    rw [Local.run,dite_eq_left d]
    exact toggle_put h _ _ (fun y => y.2 (m i) && y.2 (m j)) _ s

theorem program (H : Type) [Fintype H] (hm : Function.Injective m) (x : Word n)
    (r : Pin → Bool) (l : List Primitive) (v : ∀ g ∈ l, valid g) :
    Goes (l.map (gate H m)) (load m x r) (load m x (QuantumSparseStorage.Reversible.run l r)) := by
  induction l generalizing r with
  | nil => exact fun h s => rfl
  | cons g l ih =>
    exact (primitive H hm x r g (v g (by simp))).cat
      (ih (g.eval r) (fun a ha => v a (List.mem_cons_of_mem _ ha)))

def lut (H : Type) (m : Pin → Fin n) (f : Bool → Bool → Bool → Bool) :=
  (QuantumSparseStorage.Reversible.compile f).map (gate H m)

theorem lut_ok (H : Type) [Fintype H] (hm : Function.Injective m) (x : Word n)
    (z : x (m .scratch) = false) (f : Bool → Bool → Bool → Bool) :
    Goes (lut H m f) x (put x (m .target) (f (x (m .a)) (x (m .b)) (x (m .c)))) := by
  have a := program H hm x (x ∘ m) _ (valid_compile f)
  have before : x ∘ m = registers (x (m .a)) (x (m .b)) (x (m .c)) (x (m .target)) := by
    funext j; cases j <;> first | rfl | exact z
  have after (b : Bool) :
      registers (x (m .a)) (x (m .b)) (x (m .c)) (x (m .target) ^^ b) =
        Function.update (x ∘ m) Pin.target ((x ∘ m) .target ^^ b) := by
    funext j; cases j <;> simp [registers,z]
  rw [start,before,synthesis_correct,after,upd hm,start] at a
  exact a

end
end Frodo.Security.SeedOnly.UniformGate.StructExpr
