import UniformTranslate
import UniformTariff
import MatHeaderAlong

/-! Place a reversible block on any injection of work wires. Both oracle
ports stay in the header. Unused work wires are spectators, including
when entangled with the addressed wires or the oracle ports. -/
namespace Frodo.Security.SeedOnly.UniformGate.Placement
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open PrivateCoins Assembly Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private Source.Translate.wire_formula from UniformTranslate
variable {H : Type} {p : Profile} {n w : ℕ}

variable (f : Fin n ↪ Fin w) (r : Bits w)

/-- Fill the addressed wires from the local register and the rest from `r`. -/
def put (x : Core H n) : Core H w := (x.1, Function.extend f x.2 r)

@[simp] theorem read (x : Core H n) (i : Fin n) :
    (put f r x).2 (f i) = x.2 i := f.injective.extend_apply _ _ _

theorem outside (x : Core H n) (j : Fin w) (h : ∀ i, f i ≠ j) :
    (put f r x).2 j = r j := Function.extend_apply' _ _ _ (not_exists.mpr h)

theorem put_injective : Function.Injective (put (H:=H) f r) := by
  intro x y eq
  refine Prod.ext ?_ ?_
  · exact congrArg (fun z : Core H w => z.1) eq
  funext i
  rw [←read f r x i, ←read f r y i, eq]

theorem put_eq (x : Core H n) (y : Core H w) (header : x.1 = y.1)
    (inside : ∀ i, x.2 i = y.2 (f i))
    (rest : ∀ j, (∀ i, f i ≠ j) → r j = y.2 j) :
    put f r x = y := by
  refine Prod.ext header ?_
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    exact (read f r x i).trans (inside i)
  exact (outside f r x j (not_exists.mp h)).trans (rest j (not_exists.mp h))

theorem put_initial (p : Profile) :
    put f (fun _ => false) (initial p n) = initial p w :=
  put_eq _ _ _ _ rfl (fun _ => rfl) (fun _ _ => rfl)

theorem put_probe (x : Register p n) (i : Fin n) :
    put f r x ∈ probeBit p (f i) ↔ x ∈ probeBit p i := by
  rw [probeBit_mem,probeBit_mem,read]

private theorem replace (x : Bits n) (i : Fin n) (b : Bool) :
    Function.update (Function.extend f x r) (f i) b =
      Function.extend f (Function.update x i b) r := by
  funext j
  by_cases h : ∃ k, f k = j
  · obtain ⟨k,rfl⟩ := h
    by_cases eq : k = i
    · subst k; rw [Function.update_self,f.injective.extend_apply,Function.update_self]
    rw [Function.update_of_ne (show f k ≠ f i from fun e => eq (f.injective e)), f.injective.extend_apply,
      f.injective.extend_apply,Function.update_of_ne eq]
  rw [Function.update_of_ne (Ne.symm (not_exists.mp h i)),Function.extend_apply' _ _ _ h,
    Function.extend_apply' _ _ _ h]

def wire : Local H n → Local H w
  | .x i => .x (f i)
  | .cx a i => .cx (f a) (f i)
  | .ccx a b i => .ccx (f a) (f b) (f i)
  | .had i => .had (f i)
  | .t i => .t (f i)
  | .tdg i => .tdg (f i)
  | .read v i => .read v (f i)
  | .swap u v i => .swap u v (f i)

def op : Op p n → Op p w
  | .localGate g => .localGate (wire f g)
  | .tap j i => .tap j (f i)
  | .drive s j i => .drive s j (f i)
  | .shared => .shared
  | .privateHash => .privateHash

def lift (xs : List (Op p n)) : List (Op p w) := xs.map (op f)

@[simp] theorem length_lift (xs : List (Op p n)) :
    (lift f xs).length = xs.length := List.length_map _

@[simp] theorem lift_append (xs ys : List (Op p n)) :
    lift f (xs ++ ys) = lift f xs ++ lift f ys := List.map_append

@[simp] theorem scratch_wire (a : ℕ) (g : Local H n) :
    (wire f g).scratch a = g.scratch a := by cases g <;> rfl

@[simp] theorem gates_wire (a : ℕ) (g : Local H n) :
    (wire f g).gates a = g.gates a := by cases g <;> rfl

@[simp] theorem physical_op (q : ℕ) (g : Op p n) :
    (op f g).physical q = g.physical q := by
  cases g with
  | localGate g => exact gates_wire _ _ _
  | shared | privateHash | tap | drive => rfl

@[simp] theorem physical_lift (q : ℕ) (xs : List (Op p n)) :
    blockPhysical q (lift f xs) = blockPhysical q xs := by
  simp [blockPhysical,lift,Function.comp_def]

variable [Fintype H]

private theorem toggle (i : Fin n) (g : Core H n → Bool) (g' : Core H w → Bool)
    (h : ∀ y z, g (y,Local.flip i z) = g (y,z))
    (h' : ∀ y z, g' (y,Local.flip (f i) z) = g' (y,z))
    (pred : ∀ x, g' (put f r x) = g x) :
    Along (put f r) (Local.toggleGate i g h) (Local.toggleGate (f i) g' h') := by
  intro s t eq x
  change t (Local.toggle _ g' (put f r x)) = s (Local.toggle _ g x)
  rw [←eq]
  apply congrArg (fun y => t y)
  unfold Local.toggle
  rw [pred]
  split
  · simp only [put,Local.flip,replace,f.injective.extend_apply]
  · rfl

private theorem one (i : Fin n) (U : Unitary Bool) :
    Along (put (H:=H) f r) (Local.onWire i U) (Local.onWire (f i) U) := by
  intro s t eq x
  rw [Source.Translate.wire_formula,Source.Translate.wire_formula]
  simp only [put,f.injective.extend_apply,replace]
  apply congrArg (fun y => U y (x.2 i))
  ext b
  exact eq (x.1,Function.update x.2 i b)

theorem wire_along (g : Local H n) : Along (put f r) g.run (wire f g).run := by
  cases g with
  | x | read => apply toggle <;> intros <;> rfl
  | had | t | tdg => exact one _ _ _ _
  | cx c i =>
    by_cases h : c ≠ i
    · have h' : f c ≠ f i := fun e => h (f.injective e)
      simp only [wire,Local.run,dite_eq_left h,dite_eq_left h']
      exact toggle _ _ _ _ _ _ _ (fun _ => read ..)
    · simp only [wire,Local.run,show c = i by tauto,ne_eq,not_true_eq_false]
      exact fun _ _ eq => eq
  | ccx a b i =>
    have eq : (f a ≠ f i ∧ f b ≠ f i ∧ f a ≠ f b) ↔
        (a ≠ i ∧ b ≠ i ∧ a ≠ b) := by simp only [ne_eq,f.injective.eq_iff]
    by_cases h : a ≠ i ∧ b ≠ i ∧ a ≠ b
    · simp only [wire,Local.run,dite_eq_left h,dite_eq_left (eq.mpr h)]
      apply toggle
      intro x
      simp only [read]
    · simp only [wire,Local.run,dite_eq_right h,dite_eq_right (mt eq.mp h)]
      exact fun _ _ H => H
  | swap u v i =>
    intro s t eq x
    change t (Local.swapHeader u v (f i) (put f r x)) = s (Local.swapHeader u v i x)
    rw [←eq]
    by_cases h : x.2 i = true <;> simp [Local.swapHeader,put,f.injective.extend_apply,h]

variable (h : Tape p) (T : Table p)
theorem op_along (g : Op p n) :
    Along (put f r) (gate h T g.lower) (gate h T (op f g).lower) := by
  cases g with
  | localGate g => exact wire_along _ _ _
  | tap j i => apply toggle <;> intros <;> rfl
  | drive s j i =>
    intro a b eq x
    change b (ReplyPin.drive s j x.1 ((put f r x).2 (f i)), (put f r x).2) = _
    rw [read]
    exact eq (ReplyPin.drive s j x.1 (x.2 i), x.2)
  | shared =>
    intro s t eq x
    exact eq (((x.1.1.1,QROM.wordXor x.1.1.2 (publicCode p (Shared.read T x.1.1.1))),x.1.2),x.2)
  | privateHash =>
    intro s t eq x
    exact eq ((x.1.1,x.1.2.1,QROM.wordXor x.1.2.2 (privateCode p (h x.1.2.1))),x.2)

/-- Pull back a whole ambient state along any assignment of spectator
bits. No assumption on support or normalization is needed. -/
theorem along (h : Tape p) (T : Table p) (f : Fin n ↪ Fin w) (r : Bits w)
    (xs : List (Op p n)) :
    Along (put f r) (gate h T (block xs)) (gate h T (block (lift f xs))) := by
  induction xs with
  | nil => exact fun _ _ eq => eq
  | cons g gs ih => exact (op_along f r h T g).then_gate ih

end
end Frodo.Security.SeedOnly.UniformGate.Placement
