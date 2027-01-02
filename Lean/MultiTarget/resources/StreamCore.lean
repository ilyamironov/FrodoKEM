import RoutePrintLoop
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-! Finite routines that return a finite control value, with an actual
clock bound. Compiling a call or tail call requires no stack machine
assumption. Its next state is a target in the same finite table. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

structure Tick (α S : Type) where
  next : S
  input : Tape.Move
  work : Tape.Move
  write : Cell
  emit : Option α

def Tick.map (a : Tick α S) (f : S → γ) : Tick α γ :=
  ⟨f a.next,a.input,a.work,a.write,a.emit⟩

def Tick.step (a : Tick α S) (f : S → Option γ) : Act γ α :=
  ⟨f a.next,a.input,a.work,a.write,a.emit⟩

structure Box (α γ : Type) where
  State : Type
  finite : Fintype State
  start : State
  step : State → Cell → Cell → Tick α (State ⊕ γ)

namespace Box
variable (a : Box α γ) (b : γ → Box α δ)

def enter {R : Type} (go : a.State → R) (ret : γ → Option R) (s : a.State ⊕ γ) : Option R :=
  Sum.elim (some ∘ go) ret s

def OK (i w : Tape) (x : γ) (j v : Tape) (ys : List α) (time : ℕ) : Prop :=
  ∀ (R : Type) (c : Code R α) (go : a.State → R) (ret : γ → Option R),
    (∀ s u t, c (go s) u t = (a.step s u t).step (a.enter go ret)) →
    ∃ k ≤ time, Run c (some (go a.start)) i w (ret x) j v ys k

variable {i j l w v z : Tape} {x : γ} {y : δ} {xs ys : List α} {m n : ℕ}

theorem OK.weaken {a : Box α γ} (h : a.OK i w x j v xs m) (le : m ≤ n) :
    a.OK i w x j v xs n := by
  intro R c g r eq
  obtain ⟨k,b,e⟩ := h _ c g r eq
  exact ⟨k,b.trans le,e⟩

def one (f : Cell → Cell → Tick α γ) : Box α γ where
  State := Unit
  finite := inferInstance
  start := ()
  step _ i w := (f i w).map Sum.inr

theorem single (f : Cell → Cell → Tick α γ) (i w : Tape) (a : Tick α γ)
    (eq : f i.head w.head = a) :
    (one f).OK i w a.next (shift i a.input) (shift {w with head := a.write} a.work) a.emit.toList 1 := by
  intro R c g r e
  refine ⟨1,le_rfl,?_⟩
  rw [← List.append_nil a.emit.toList]
  refine .step (a.step r) ?_ .done
  erw [e]
  change ((f i.head w.head).map _).step _ = _
  rw [eq]
  rfl

def done (x : γ) : Box α γ := one fun _ w => ⟨x,.stay,.stay,w,none⟩

theorem done_ok (x : γ) (i w : Tape) : (done (α:=α) x).OK i w x i w [] 1 :=
  single _ _ _ ⟨x,.stay,.stay,w.head,none⟩ rfl

def bind [Fintype γ] : Box α δ where
  State := a.State ⊕ (Σ x, (b x).State)
  finite := by
    letI := a.finite
    letI : ∀ x, Fintype (b x).State := fun x => (b x).finite
    infer_instance
  start := .inl a.start
  step
    | .inl s, i, w => (a.step s i w).map (Sum.elim (Sum.inl ∘ Sum.inl)
        (fun x => .inl (.inr ⟨x,(b x).start⟩)))
    | .inr ⟨x,s⟩, i, w => ((b x).step s i w).map (Sum.elim
        (fun z => .inl (.inr ⟨x,z⟩)) Sum.inr)

theorem seq [Fintype γ] {a : Box α γ} {b : γ → Box α δ}
    (h : a.OK i w x j v xs m) (h' : (b x).OK j v y l z ys n) :
    (a.bind b).OK i w y l z (xs ++ ys) (m+n) := by
  intro R c g r e
  obtain ⟨k,le,hk⟩ := h _ c (fun s => g (.inl s))
    (fun u => some (g (.inr ⟨u,(b u).start⟩))) (by
      intro s p t
      erw [e]
      simp only [bind,Tick.map,Tick.step,enter]
      cases (a.step s p t).next <;> rfl)
  obtain ⟨t,lt,ht⟩ := h' _ c (fun s => g (.inr ⟨x,s⟩)) r (by
    intro s p t
    erw [e]
    simp only [bind,Tick.map,Tick.step,enter]
    cases ((b x).step s p t).next <;> rfl)
  exact ⟨_,Nat.add_le_add le lt,hk.trans ht⟩

variable [Fintype S] (f : S → Box α (S ⊕ γ))

def loop (s : S) : Box α γ where
  State := Σ t, (f t).State
  finite := by
    letI : ∀ x, Fintype (f x).State := fun x => (f x).finite
    infer_instance
  start := ⟨s,(f s).start⟩
  step
    | ⟨x,t⟩, i, w => ((f x).step t i w).map (Sum.elim
        (fun z => .inl ⟨x,z⟩) (Sum.elim (fun y => .inl ⟨y,(f y).start⟩) Sum.inr))

theorem cycle {s : S} {u : S ⊕ γ} (h : (f s).OK i w u j v xs m)
    (tail : match u with
      | .inl t => (loop f t).OK j v x l z ys n
      | .inr y => y = x ∧ j = l ∧ v = z ∧ ys = []) :
    (loop f s).OK i w x l z (xs ++ ys) (m+n) := by
  intro R c g r e
  let exit := Sum.elim (fun t => some (g ⟨t,(f t).start⟩)) r
  obtain ⟨k,le,hk⟩ := h _ c (fun a => g ⟨s,a⟩) exit (by
    intro a p t
    erw [e]
    simp only [loop,Tick.map,Tick.step,enter]
    cases ((f s).step a p t).next with
    | inl => rfl
    | inr u => cases u <;> rfl)
  cases u with
  | inl t =>
    change (loop f t).OK _ _ _ _ _ _ _ at tail
    obtain ⟨b,lb,hb⟩ := tail _ c g r e
    exact ⟨_,Nat.add_le_add le lb,hk.trans hb⟩
  | inr y =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tail
    rw [List.append_nil]
    exact ⟨_,le.trans (Nat.le_add_right ..),hk⟩

theorem stop {s : S} (h : (f s).OK i w (.inr x) j v xs m) :
    (loop f s).OK i w x j v xs m := by
  rw [← List.append_nil xs, ← Nat.add_zero m]
  exact cycle f h ⟨rfl,rfl,rfl,rfl⟩

theorem again {s t : S} (h : (f s).OK i w (.inl t) j v xs m)
    (h' : (loop f t).OK j v x l z ys n) :
    (loop f s).OK i w x l z (xs ++ ys) (m+n) :=
  cycle f h h'

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
