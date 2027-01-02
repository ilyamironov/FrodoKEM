import RoutePrintClock
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-! Postcomposition for an arbitrary two-tape generator. Each source
transition is performed once. A finite drain phase then emits the word
selected by the transducer, without moving either head. Silent source
steps leave the transducer state unchanged. -/
namespace Frodo.Security.Simulation.UniformCircuit
open Routine
noncomputable section
set_option linter.unusedSectionVars false
variable {S α β : Type}

structure Transducer (S α β : Type) where
  start : S
  update : S → α → S
  output : S → α → List β
  width : ℕ
  fit : ∀ s a, (output s a).length ≤ width

namespace Transducer

def finite [Fintype S] [Fintype α] (s : S) (f : S → α → S) (g : S → α → List β) :
    Transducer S α β where
  start := s
  update := f
  output := g
  width := Finset.univ.sup (fun p : S × α => (g p.1 p.2).length)
  fit t a := Finset.le_sup (f := fun p : S × α => (g p.1 p.2).length)
    (Finset.mem_univ (t,a))

variable (d : Transducer S α β)

def stream : S → List α → List β
  | _, [] => []
  | s, a :: xs => d.output s a ++ stream (d.update s a) xs

def advance (s : S) (o : Option α) : S := o.elim s (d.update s)
def burst (s : S) (o : Option α) : List β := o.elim [] (d.output s)

theorem burst_length (s : S) (o : Option α) : (d.burst s o).length ≤ d.width := by
  cases o with
  | none => exact Nat.zero_le _
  | some a => exact d.fit s a

theorem stream_step (s : S) (o : Option α) (xs : List α) :
    d.stream s (o.toList ++ xs) = d.burst s o ++ d.stream (d.advance s o) xs := by
  cases o <;> rfl

variable [Fintype α] (m : Machine α)
abbrev State := (Fin m.states × S) ⊕
    (Option (Fin m.states) × S × Option α × Fin (d.width+1))

def resume (z : Option (Fin m.states)) (s : S) : Option (d.State m) :=
  z.map fun i => Sum.inl (i,s)

def code : Code (d.State m) β
  | .inl (i,s) => fun b w =>
    let a := m.delta i b w
    ⟨some (.inr (a.next,s,a.emit,0)),a.input,a.work,a.write,none⟩
  | .inr (z,s,o,j) => fun _ w =>
    if h : j.val < d.width then
      ⟨some (.inr (z,s,o,⟨j.val+1,Nat.succ_lt_succ h⟩)),.stay,.stay,w,(d.burst s o)[j.val]?⟩
    else ⟨d.resume m z (d.advance s o),.stay,.stay,w,none⟩

theorem drain (z : Option (Fin m.states)) (s : S) (o : Option α) (i w : Tape)
    (k j : ℕ) (h : j+k = d.width) :
    Run (d.code m) (some (.inr (z,s,o,⟨j,by omega⟩))) i w
      (d.resume m z (d.advance s o)) i w ((d.burst s o).drop j) (k+1) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at h
    subst j
    rw [List.drop_eq_nil_of_le (d.burst_length s o)]
    exact .step ⟨d.resume m z (d.advance s o),.stay,.stay,w.head,none⟩ (by simp [code]) .done
  | succ k ih =>
    have lt : j < d.width := by omega
    rw [List.drop_eq_getElem?_toList_append]
    exact .step ⟨some (Sum.inr (z,s,o,⟨j+1,Nat.succ_lt_succ lt⟩) : d.State m),
      .stay,.stay,w.head,(d.burst s o)[j]?⟩ (by simp [code,lt]) (ih (j+1) (by omega))

theorem simulate (k : ℕ) (c : Config m.states α) (s : S)
    (halt : (m.fromConfig k c).state = none) :
    ∃ ys t, (m.fromConfig k c).output = c.output ++ ys ∧ t ≤ k*(d.width+2) ∧
      Run (d.code m) (d.resume m c.state s) (clean c.input) (clean c.work)
        none (clean (m.fromConfig k c).input) (clean (m.fromConfig k c).work)
        (d.stream s ys) t := by
  induction k generalizing c s with
  | zero =>
    change c.state = none at halt
    rw [halt]
    exact ⟨[],0,(List.append_nil _).symm,Nat.zero_le _,.done⟩
  | succ k ih =>
    cases h : c.state with
    | none =>
      rw [m.halted h]
      exact ⟨[],0,(List.append_nil _).symm,Nat.zero_le _,.done⟩
    | some z =>
      let a := m.delta z c.input.head c.work.head
      rw [Machine.fromConfig] at halt ⊢
      obtain ⟨ys,t,eq,le,r⟩ := ih (m.step c) (d.advance s a.emit) halt
      have one : m.step c = ⟨a.next,c.input.move a.input,
          ({c.work with head := a.write} : Tape).move a.work,a.emit.toList ++ c.rev⟩ := by
        simp [Machine.step,h,a]
      refine ⟨a.emit.toList ++ ys,d.width+1+t+1,?_,?_,?_⟩
      · rw [eq]
        have o : (m.step c).output = c.output ++ a.emit.toList := by
          rw [one]
          cases a.emit <;> simp [Config.output]
        rw [o,List.append_assoc]
      · rw [Nat.succ_mul]; omega
      · rw [d.stream_step]
        have mid := d.drain m a.next s a.emit (clean (m.step c).input)
          (clean (m.step c).work) d.width 0 (Nat.zero_add _)
        rw [List.drop_zero] at mid
        have state : (m.step c).state = a.next := by rw [one]
        rw [state] at r
        have input : clean (m.step c).input = shift (clean c.input) a.input := by
          rw [one]; exact clean_move ..
        have work : clean (m.step c).work =
            shift {clean c.work with head := a.write} a.work := by
          rw [one]; exact clean_move ..
        have rest := mid.trans r
        rw [input,work] at rest
        exact .step ⟨some (Sum.inr (a.next,s,a.emit,0) : d.State m),a.input,a.work,a.write,none⟩
          rfl rest

variable [Fintype S] [Fintype β]

def convert : Machine β :=
  machine (d.code m) (.inl (m.start,d.start))

theorem emits {n k : ℕ} {bs : List Bool} {ys : List α}
    (h : m.emits n bs k ys) :
    (d.convert m).emits n bs (k*(d.width+2)) (d.stream d.start ys) := by
  obtain ⟨xs,t,eq,le,r⟩ := d.simulate m k (m.init n bs) d.start h.1
  have same : ys = xs := h.2.symm.trans eq
  subst ys
  obtain ⟨_,_,ok⟩ := realize (d.code m) (.inl (m.start,d.start)) r
    (m.init n bs).input (m.init n bs).work [] rfl rfl
  change (d.convert m).run n bs t = _ at ok
  have short : (d.convert m).emits n bs t (d.stream d.start xs) := by
    unfold Machine.emits
    rw [ok]
    refine ⟨rfl,?_⟩
    simp [cfg,Config.output]
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le le
  rw [ej]
  exact (d.convert m).emits_more short j

end Transducer

namespace Uniform
variable [Fintype α] [Fintype β] [Fintype S] {X : ℕ → Type}
    {input : ∀ n, X n → List Bool} {output : ∀ n, X n → List α}
    (u : Uniform input output)

def transduce (d : Transducer S α β) :
    Uniform input (fun n x => d.stream d.start (output n x)) where
  machine := d.convert u.machine
  time n := u.time n * (d.width+2)
  polynomial := u.polynomial.mul (Poly.const _)
  generates n x := d.emits u.machine (u.generates n x)

def flatMap (g : α → List β) : Uniform input (fun n x => (output n x).flatMap g) :=
  let d := Transducer.finite () (fun _ _ => ()) (fun _ => g)
  let v := u.transduce d
  have h : ∀ l : List α, d.stream () l = l.flatMap g := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Transducer.stream, List.flatMap_cons]
      exact congrArg (g a ++ ·) ih
  ⟨v.machine,v.time,v.polynomial,fun n x => by rw [← h]; exact v.generates n x⟩

end Uniform
end
end Frodo.Security.Simulation.UniformCircuit
