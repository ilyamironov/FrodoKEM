import UniformTranslateDecode
import QAssembler

/-! Work and expansion instructions in a common register. The auxiliary
bits are spectators even when their state is entangled with the source. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open private Source.Translate.wire_formula from UniformTranslate
namespace Suffix
variable {A : Type} [Fintype A] {n : ℕ}

def append (r : Bits k) (x : Core A n) : Core A (n+k) := (x.1,concat (x.2,r))

def Slice (r : Bits k) (U : Unitary (Core A n)) (V : Unitary (Core A (n+k))) :=
  ∀ (s : State (Core A n)) (t : State (Core A (n+k))),
    (∀ x, t (append r x) = s x) → ∀ x, V t (append r x) = U s x

theorem low (x : Bits n) (r : Bits k) (i : Fin n) :
    concat (x,r) (Fin.castAdd k i) = x i := by simp [concat,finSumFinEquiv]

theorem high (x : Bits n) (r : Bits k) (i : Fin k) :
    concat (x,r) (Fin.natAdd n i) = r i := by simp [concat,finSumFinEquiv]

theorem ne (i : Fin n) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd n j := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [Fin.val_castAdd,Fin.val_natAdd] at h
  omega

theorem replace (x : Bits n) (r : Bits k) (i : Fin n) (b : Bool) :
    Function.update (concat (x,r)) (Fin.castAdd k i) b =
      concat (Function.update x i b,r) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro l
    by_cases h : l = i
    · subst l; simp [low]
    have e : Fin.castAdd k l ≠ Fin.castAdd k i := by simpa
    rw [Function.update_of_ne e, low, low, Function.update_of_ne h]
  · intro l
    rw [Function.update_of_ne (ne i l).symm, high, high]

private theorem toggle (r : Bits k) (i : Fin n)
    (f : Core A n → Bool) (g : Core A (n+k) → Bool)
    (h : ∀ y z, f (y,Local.flip i z) = f (y,z))
    (h' : ∀ y z, g (y,Local.flip (Fin.castAdd k i) z) = g (y,z))
    (read : ∀ x, g (append r x) = f x) :
    Slice r (Local.toggleGate i f h) (Local.toggleGate (Fin.castAdd k i) g h') := by
  intro s t eq x
  change t (Local.toggle _ g (append r x)) = s (Local.toggle _ f x)
  rw [←eq]
  apply congrArg (fun y => t y)
  unfold Local.toggle
  rw [read]
  split
  · simp only [append, Local.flip, replace, low]
  · rfl

private theorem wire (r : Bits k) (i : Fin n) (U : Unitary Bool) :
    Slice (A := A) r (Local.onWire i U) (Local.onWire (Fin.castAdd k i) U) := by
  intro s t eq x
  rw [Source.Translate.wire_formula,Source.Translate.wire_formula]
  simp only [append,low,replace]
  apply congrArg (fun y => U y (x.2 i))
  ext b
  exact eq (x.1, Function.update x.2 i b)

theorem on_gate (r : Bits k) (g : Translate.Gate n) :
    Slice r (g.emit A id).run (g.emit A (Fin.castAdd k)).run := by
  cases g with
  | flip => apply toggle <;> intros <;> rfl
  | had | t | tdg => exact wire _ _ _
  | cx c i =>
    by_cases h : c ≠ i
    · have h' : Fin.castAdd k c ≠ Fin.castAdd k i := by simpa
      simp only [Translate.Gate.emit,id_eq,Local.run,dite_eq_left h,dite_eq_left h']
      exact toggle _ _ _ _ _ _ (fun _ => low ..)
    · simp only [Translate.Gate.emit,id_eq,Local.run,show c = i by tauto,ne_eq,not_true_eq_false]
      exact fun _ _ H => H
  | ccx a b i =>
    have eq : (Fin.castAdd k a ≠ Fin.castAdd k i ∧ Fin.castAdd k b ≠ Fin.castAdd k i ∧
        Fin.castAdd k a ≠ Fin.castAdd k b) ↔ (a ≠ i ∧ b ≠ i ∧ a ≠ b) := by simp
    by_cases h : a ≠ i ∧ b ≠ i ∧ a ≠ b
    · simp only [Translate.Gate.emit,id_eq,Local.run,dite_eq_left h,dite_eq_left (eq.mpr h)]
      apply toggle
      intro x
      simp only [append,low]
    · simp only [Translate.Gate.emit,id_eq,Local.run,dite_eq_right h,dite_eq_right (mt eq.mp h)]
      exact fun _ _ H => H

abbrev width (p : Profile) (w : ℕ) := Translate.width p w

def push (p : Profile) (k : ℕ) : Translate.Command w → Op p (width p w + k)
  | .action g => .localGate (g.emit _ (fun i => Fin.castAdd k (Fin.natAdd (Translate.spill p) i)))
  | .expand => .shared

theorem step (r : Bits k) (h : Tape p) (T : Table p) (cmd : Translate.Command w) :
    Slice r (gate h T (Translate.emit p cmd).lower) (gate h T (push p k cmd).lower) := by
  cases cmd with
  | expand => exact fun _ _ H x => H ( ((x.1.1.1,QROM.wordXor x.1.1.2
      (publicCode p (Shared.read T x.1.1.1))),x.1.2), x.2)
  | action g =>
    let f (i : Fin (w+1)) := Fin.natAdd (Translate.spill p) i
    cases g with
    | flip i => exact on_gate r (.flip (f i))
    | cx c i => exact on_gate r (.cx (f c) (f i))
    | ccx a b i => exact on_gate r (.ccx (f a) (f b) (f i))
    | had i => exact on_gate r (.had (f i))
    | t i => exact on_gate r (.t (f i))
    | tdg i => exact on_gate r (.tdg (f i))

theorem program (r : Bits k) (h : Tape p) (T : Table p) (xs : List (Translate.Command w)) :
    Slice r (gate h T (block (xs.map (Translate.emit p))))
      (gate h T (block (xs.map (push p k)))) := by
  induction xs with
  | nil => exact fun _ _ H => H
  | cons cmd xs ih =>
    intro s t eq
    exact ih _ _ (step r h T cmd _ _ eq)

end Suffix
end
end Frodo.Security.SeedOnly.UniformGate.Physical
