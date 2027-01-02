import UniformMachine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-! Composable finite routines for the description machine. In a proof of a
run we can omit trailing blanks. The implementation still moves the actual
heads, writes one work cell, and emits at most one symbol per transition. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine
noncomputable section
set_option linter.unusedSectionVars false

abbrev Cell := Option Bool
abbrev Side := List Cell

def push (a : Cell) (l : Side) : Side :=
  match a, l with
  | none, [] => []
  | _, _ => a :: l

def trim : Side → Side
  | [] => []
  | a :: l => push a (trim l)

@[simp] theorem trim_bits (l : List Bool) : trim (l.map some) = l.map some := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [trim,ih,push]

def clean (t : Tape) : Tape := ⟨trim t.left,t.head,trim t.right⟩

theorem clean_load (l : List Bool) : clean (Tape.load l) = Tape.load l := by
  cases l <;> simp [clean,Tape.load,Tape.blank,trim]

def shift (t : Tape) : Tape.Move → Tape
  | .stay => t
  | .right => ⟨push t.head t.left, t.right.head?.join, t.right.tail⟩
  | .left => ⟨t.left.tail, t.left.head?.join, push t.head t.right⟩

theorem clean_move (t : Tape) (d : Tape.Move) : clean (t.move d) = shift (clean t) d := by
  rcases t with ⟨l,h,r⟩
  cases d with
  | stay => rfl
  | right =>
    cases r with
    | nil => rfl
    | cons x r =>
      simp only [Tape.move,clean,shift,trim]
      cases x <;> cases trim r <;> rfl
  | left =>
    cases l with
    | nil => rfl
    | cons x l =>
      simp only [Tape.move,clean,shift,trim]
      cases x <;> cases trim l <;> rfl

variable {α S R : Type}

structure Act (S α : Type) where
  next : Option S
  input : Tape.Move := .stay
  work : Tape.Move := .stay
  write : Cell := none
  emit : Option α := none

abbrev Code (S α : Type) := S → Cell → Cell → Act S α

def Act.bind (a : Act S α) (f : Option S → Option R) : Act R α :=
  ⟨f a.next,a.input,a.work,a.write,a.emit⟩

def Code.lift (c : Code S α) (f : S → R) (ret : Option R) (s : S) (i w : Cell) : Act R α :=
  (c s i w).bind (fun t => (t.map f).or ret)

inductive Run (c : Code S α) :
    Option S → Tape → Tape → Option S → Tape → Tape → List α → ℕ → Prop where
  | done {s i w} : Run c s i w s i w [] 0
  | step {s i w t j v ys k} (a : Act S α) (eq : c s i.head w.head = a)
      (rest : Run c a.next (shift i a.input) (shift {w with head := a.write} a.work) t j v ys k) :
      Run c (some s) i w t j v (a.emit.toList ++ ys) (k+1)

namespace Run
variable {c : Code S α} {s t u : Option S} {xs ys : List α} {i j l w v r : Tape} {k m : ℕ}

theorem trans (h : Run c s i w t j v xs k) (h' : Run c t j v u l r ys m) :
    Run c s i w u l r (xs ++ ys) (k+m) := by
  induction h with
  | done => simpa using h'
  | step a eq _ ih =>
    rw [Nat.succ_add,List.append_assoc]
    exact .step a eq (ih h')

theorem lift (h : Run c s i w t j v xs k) (d : Code R α) (f : S → R) (ret : Option R)
    (ok : ∀ z, d (f z) = c.lift f ret z) :
    Run d ((s.map f).or ret) i w ((t.map f).or ret) j v xs k := by
  induction h with
  | done => exact .done
  | step a eq _ ih =>
    exact .step (a.bind (fun o => (o.map f).or ret)) (by rw [ok,Code.lift,eq]) ih
end Run

section
variable [Fintype S] [Fintype α] (c : Code S α) (s : S)

def machine : Machine α where
  states := Fintype.card S
  start := Fintype.equivFin S s
  delta z i w :=
    let a := c ((Fintype.equivFin S).symm z) i w
    ⟨a.next.map (Fintype.equivFin S),a.input,a.work,a.write,a.emit⟩

def cfg (z : Option S) (i w : Tape) (rev : List α) : Config (machine c s).states α :=
  ⟨z.map (Fintype.equivFin S),i,w,rev⟩

theorem realize {z t : Option S} {xs : List α} {i j w v : Tape} {k : ℕ}
    (h : Run c z i w t j v xs k)
    (ii ww : Tape) (rev : List α) (hi : clean ii = i) (hw : clean ww = w) :
    ∃ j' v', (machine c s).fromConfig k (cfg c s z ii ww rev) =
      cfg c s t j' v' (xs.reverse ++ rev) := by
  induction h generalizing ii ww rev with
  | done => exact ⟨ii,ww,rfl⟩
  | @step z i w t j v ys k a eq _ ih =>
    subst i w
    specialize ih (ii.move a.input) (({ww with head := a.write} : Tape).move a.work)
      (a.emit.toList ++ rev) (clean_move ..) (clean_move ..)
    have single : a.emit.toList.reverse = a.emit.toList := by cases a.emit <;> rfl
    have he : c z ii.head ww.head = a := eq
    have one : (machine c s).step (cfg c s (some z) ii ww rev) =
        cfg c s a.next (ii.move a.input) (({ww with head := a.write} : Tape).move a.work)
          (a.emit.toList ++ rev) := by
      simp only [machine,Machine.step,cfg,Option.map_some,Equiv.symm_apply_apply,he]
    rw [Machine.fromConfig,one,List.reverse_append,single,List.append_assoc]
    exact ih

theorem emits {n k : ℕ} {bs : List Bool} {xs : List α}
    (h : Run c (some s) (Tape.load (List.replicate n true ++ false :: bs)) Tape.blank
      none (Tape.load (List.replicate n true ++ false :: bs)) Tape.blank xs k) :
    (machine c s).emits n bs k xs := by
  obtain ⟨_,_,eq⟩ := realize c s h _ Tape.blank [] (clean_load _) rfl
  unfold Machine.emits Machine.run
  change (machine c s).fromConfig k ((machine c s).init n bs) = _ at eq
  rw [eq]
  simp [cfg,Config.output]
  rfl

end
end
end Frodo.Security.Simulation.UniformCircuit.Routine
