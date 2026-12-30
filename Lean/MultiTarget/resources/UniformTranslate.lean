import UniformSource
import UniformTape
import UniformBasis

/-! Repartition the source port, preserving the full coherent reply.
Single-wire gates and the external tagged query act on this fixed layout. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}

namespace Translate
open PrivateCoins Assembly

def spill (p : Profile) := 8*p.seedSEBytes

def split (p : Profile) : QROM.Word (Figure5QuantumCPA.width p) ≃
    Bits (p.secBytes*8) × Bits (spill p) :=
  let e : Figure5QuantumCPA.width p = p.secBytes*8 + spill p := by
    unfold Figure5QuantumCPA.width spill
    ring
  (Equiv.cast (congrArg Bits e)).trans concat.symm

def divide (p : Profile) : Frame p ≃ Header p × Bits (spill p) where
  toFun x := ((x.1,x.2.1,(split p x.2.2).1),(split p x.2.2).2)
  invFun x := (x.1.1,x.1.2.1,(split p).symm (x.1.2.2,x.2))
  left_inv _ := by simp
  right_inv _ := by simp

variable {A B : Type} [Fintype A] [Fintype B] {k n : ℕ}
def extend (e : A ≃ B × Bits k) (n : ℕ) : Core A n ≃ Core B (k+n) where
  toFun x := ((e x.1).1,concat ((e x.1).2,x.2))
  invFun y := (e.symm (y.1,(concat.symm y.2).1),(concat.symm y.2).2)
  left_inv _ := by simp
  right_inv _ := by simp

abbrev width (p : Profile) (w : ℕ) := spill p+(w+1)
def reorder (p : Profile) (w : ℕ) : Wires p w ≃ Register p (width p w) :=
  (view p w).trans (extend (divide p) _)

def Agrees (e : A ≃ B) (U : Unitary A) (V : Unitary B) :=
  ∀ (s : State A) (t : State B), (∀ x, t (e x) = s x) → ∀ x, V t (e x) = U s x

theorem join {e : A ≃ B} {U U' : Unitary A} {V V' : Unitary B}
    (a : Agrees e U V) (b : Agrees e U' V') :
    Agrees e (U.trans U') (V.trans V') :=
  fun s t h => b _ _ (a s t h)

private theorem upper (a : Bits k) (b : Bits n) (i : Fin n) :
    concat (a,b) (Fin.natAdd k i) = b i := by simp [concat,finSumFinEquiv]

private theorem replace (a : Bits k) (b : Bits n) (i : Fin n) (v : Bool) :
    Function.update (concat (a,b)) (Fin.natAdd k i) v =
      concat (a,Function.update b i v) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro m
    have h : Fin.castAdd n m ≠ Fin.natAdd k i := by
      intro eq
      have E := congrArg Fin.val eq
      simp only [Fin.val_castAdd,Fin.val_natAdd] at E
      omega
    simp [Function.update_of_ne h,concat,finSumFinEquiv]
  · intro m
    by_cases h : m = i
    · subst m; simp [upper]
    have ne : Fin.natAdd k m ≠ Fin.natAdd k i := by simpa
    simp [Function.update_of_ne h,Function.update_of_ne ne,upper]

private theorem toggle (e : A ≃ B × Bits k) (i : Fin n)
    (pred : Core A n → Bool) (pred' : Core B (k+n) → Bool)
    (inv : ∀ y z, pred (y,Local.flip i z) = pred (y,z))
    (inv' : ∀ y z, pred' (y,Local.flip (Fin.natAdd k i) z) = pred' (y,z))
    (test : ∀ x, pred' (extend e n x) = pred x) :
    Agrees (extend e n) (Local.toggleGate i pred inv)
      (Local.toggleGate (Fin.natAdd k i) pred' inv') := by
  intro s t h x
  change t (Local.toggle _ pred' (extend e n x)) = s (Local.toggle _ pred x)
  rw [← h]
  apply congrArg (fun y => t y)
  unfold Local.toggle
  rw [test]
  split
  · simp only [extend,Equiv.coe_fn_mk,Local.flip,replace,upper]
  · rfl

private theorem wire_formula (i : Fin n) (U : Unitary Bool) (s : State (Core A n))
    (x : Core A n) :
    Local.onWire i U s x =
      U (WithLp.toLp 2 fun b => s (x.1,Function.update x.2 i b)) (x.2 i) := by
  rw [Local.onWire,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.piLpCongrLeft_symm]
  change U (WithLp.toLp 2 fun b =>
    s ((Local.separate (H:=A) i).symm (((Local.separate (H:=A) i) x).1,b))) (x.2 i) = _
  apply congrArg (fun z : State Bool => U z (x.2 i))
  ext b
  simp only
  apply congrArg (fun y => s y)
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = i <;> simp [Local.separate,h]

private theorem wire (e : A ≃ B × Bits k) (i : Fin n) (U : Unitary Bool) :
    Agrees (extend e n) (Local.onWire i U) (Local.onWire (Fin.natAdd k i) U) := by
  intro s t h x
  rw [wire_formula,wire_formula]
  change U (WithLp.toLp 2 fun b => t ((e x.1).1, Function.update (concat ((e x.1).2,x.2))
    (Fin.natAdd k i) b)) (concat ((e x.1).2,x.2) (Fin.natAdd k i)) = _
  rw [upper]
  apply congrArg (fun z : State Bool => U z (x.2 i))
  ext b
  simp only [replace]
  exact h (x.1, Function.update x.2 i b)

inductive Gate (n : ℕ)
  | flip (i : Fin n)
  | cx (a i : Fin n)
  | ccx (a b i : Fin n)
  | had (i : Fin n)
  | t (i : Fin n)
  | tdg (i : Fin n)

def Gate.emit (H : Type) {m : ℕ} (f : Fin n → Fin m) : Gate n → Local H m
  | .flip i => .x (f i)
  | .cx c i => .cx (f c) (f i)
  | .ccx a b i => .ccx (f a) (f b) (f i)
  | .had i => .had (f i)
  | .t i => .t (f i)
  | .tdg i => .tdg (f i)

theorem local_ok (e : A ≃ B × Bits k) (g : Gate n) :
    Agrees (extend e n) (g.emit A id).run (g.emit B (Fin.natAdd k)).run := by
  cases g with
  | flip => apply toggle <;> intros <;> rfl
  | had | t | tdg => exact wire _ _ _
  | cx c i =>
    by_cases h : c ≠ i
    · have h' : Fin.natAdd k c ≠ Fin.natAdd k i := by simpa
      simp only [Gate.emit,id_eq,Local.run,dite_eq_left h,dite_eq_left h']
      exact toggle _ _ _ _ _ _ (fun _ => upper ..)
    · simp only [Gate.emit,id_eq,Local.run,show c = i by tauto,ne_eq,not_true_eq_false]
      exact fun s t H => H
  | ccx a b i =>
    have eq : (Fin.natAdd k a ≠ Fin.natAdd k i ∧ Fin.natAdd k b ≠ Fin.natAdd k i ∧
        Fin.natAdd k a ≠ Fin.natAdd k b) ↔ (a ≠ i ∧ b ≠ i ∧ a ≠ b) := by simp
    by_cases h : a ≠ i ∧ b ≠ i ∧ a ≠ b
    · simp only [Gate.emit,id_eq,Local.run,dite_eq_left h,dite_eq_left (eq.mpr h)]
      apply toggle
      intro x
      simp only [extend,Equiv.coe_fn_mk,upper]
    · simp only [Gate.emit,id_eq,Local.run,dite_eq_right h,dite_eq_right (mt eq.mp h)]
      exact fun s t H => H

theorem local_register (g : Gate (w+1)) :
    Agrees (reorder p w) (localGate (g.emit (Frame p) id))
      (g.emit (Header p) (Fin.natAdd (spill p))).run := by
  intro s t h x
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (view p w)
  have ht : ∀ i, t (extend (divide p) (w+1) i) = D s i := by
    intro i
    obtain ⟨a,rfl⟩ := (view p w).surjective i
    change t (reorder p w a) = s ((view p w).symm (view p w a))
    rw [h,Equiv.symm_apply_apply]
  rw [localGate,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  exact local_ok (divide p) g _ _ ht (view p w x)

theorem shared_register (T : Table p) :
    Agrees (reorder p w) ((shared p w).run T) ((expand p (width p w)).run T) := by
  intro s t h x
  exact h (x.1,x.2.1,(x.2.2.1.1,QROM.wordXor x.2.2.1.2
    (publicCode p (Shared.read T x.2.2.1.1))),x.2.2.2)

inductive Command (w : ℕ)
  | action (g : Gate (w+1))
  | expand

def emit (p : Profile) : Command w → Op p (width p w)
  | .action g => .localGate (g.emit (Header p) (Fin.natAdd (spill p)))
  | .expand => .shared

def meaning (T : Table p) : Command w → Unitary (Wires p w)
  | .action g => localGate (g.emit (Frame p) id)
  | .expand => (shared p w).run T

def eval (T : Table p) : List (Command w) → Unitary (Wires p w)
  | [] => LinearIsometryEquiv.refl ℂ _
  | g :: gs => (meaning T g).trans (eval T gs)

theorem one (h : Tape p) (T : Table p) (a : Command w) :
    Agrees (reorder p w) (meaning T a) (gate h T (emit p a).lower) := by
  cases a with
  | action g => exact local_register g
  | expand => exact shared_register T

theorem whole (h : Tape p) (T : Table p) (xs : List (Command w)) :
    Agrees (reorder p w) (eval T xs) (gate h T (block (xs.map (emit p)))) := by
  induction xs with
  | nil => exact fun _ _ H => H
  | cons g gs ih => exact join (one h T g) ih

def layout (e : A ≃ B) : Layout (fun _ : A => 0) 0 B :=
  ⟨e, fun _ _ _ _ h => e.injective h⟩

theorem packed (e : A ≃ B) (s : State A) (x : A) :
    (layout e).pack s (e x) = s x :=
  (layout e).at_label (v := s) (fun _ hi => False.elim (Nat.lt_irrefl _ hi)) x le_rfl

theorem basis {e : A ≃ B} {U : Unitary A} {V : Unitary B}
    (a : Agrees e U V) : BasisGate (layout e) U V := by
  intro i _
  rw [← (layout e).single]
  ext b
  obtain ⟨x,rfl⟩ := e.surjective b
  rw [a _ _ (packed e _),packed]

theorem compile (h : Tape p) (T : Table p) (xs : List (Command w)) :
    BasisGate (layout (reorder p w)) (eval T xs) (gate h T (block (xs.map (emit p)))) :=
  basis (whole h T xs)


theorem probe (i : Fin (w+1)) (x : Wires p w) :
    reorder p w x ∈ probeBit p (Fin.natAdd (spill p) i) ↔ x.2.2.2 i = true := by
  rw [probeBit_mem]
  change concat ((divide p ((view p w) x).1).2,x.2.2.2) (Fin.natAdd (spill p) i) = true ↔ _
  rw [upper]

end Translate
end
end Frodo.Security.SeedOnly.UniformGate.Source
