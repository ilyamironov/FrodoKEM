import RoutePrintTransducer

/-! Two extra ticks expose the beginning and end of a stream to a finite
transducer. In particular, the readout cursor can depend on every opcode
including the last opcode emitted on a halting transition. -/
namespace Frodo.Security.Simulation.UniformCircuit
open Routine
noncomputable section
variable {α : Type} [Fintype α]

namespace Frame
variable (m : Machine α)

abbrev State := Bool ⊕ Fin m.states
def mark : Option (Fin m.states) → State m
  | none => .inl true
  | some z => .inr z

def code : Code (State m) (α ⊕ Bool)
  | .inl false => fun _ w => ⟨some (Sum.inr m.start : State m),.stay,.stay,w,some (Sum.inr false : α ⊕ Bool)⟩
  | .inl true => fun _ w => ⟨none,.stay,.stay,w,some (Sum.inr true : α ⊕ Bool)⟩
  | .inr z => fun i w =>
    let a := m.delta z i w
    ⟨some (mark m a.next),a.input,a.work,a.write,a.emit.map Sum.inl⟩

def framed (ys : List α) : List (α ⊕ Bool) :=
  Sum.inr false :: (ys.map Sum.inl ++ [Sum.inr true])

theorem simulate (k : ℕ) (c : Config m.states α) (halt : (m.fromConfig k c).state = none) :
    ∃ ys t, (m.fromConfig k c).output = c.output ++ ys ∧ t ≤ k+1 ∧
      Run (code m) (some (mark m c.state)) (clean c.input) (clean c.work)
        none (clean (m.fromConfig k c).input) (clean (m.fromConfig k c).work)
        (ys.map Sum.inl ++ [Sum.inr true]) t := by
  induction k generalizing c with
  | zero =>
    change c.state = none at halt
    rw [halt]
    exact ⟨[],1,(List.append_nil _).symm,le_rfl,
      .step ⟨none,.stay,.stay,c.work.head,some (Sum.inr true : α ⊕ Bool)⟩ rfl .done⟩
  | succ k ih =>
    cases h : c.state with
    | none =>
      rw [m.halted h]
      exact ⟨[],1,(List.append_nil _).symm,by omega,
        .step ⟨none,.stay,.stay,c.work.head,some (Sum.inr true : α ⊕ Bool)⟩ rfl .done⟩
    | some z =>
      let a := m.delta z c.input.head c.work.head
      rw [Machine.fromConfig] at halt ⊢
      obtain ⟨ys,t,eq,le,r⟩ := ih (m.step c) halt
      have one : m.step c = ⟨a.next,c.input.move a.input,
          ({c.work with head := a.write} : Tape).move a.work,a.emit.toList ++ c.rev⟩ := by
        simp [Machine.step,h,a]
      refine ⟨a.emit.toList ++ ys,t+1,?_,by omega,?_⟩
      · rw [eq]
        have o : (m.step c).output = c.output ++ a.emit.toList := by
          rw [one]
          cases a.emit <;> simp [Config.output]
        rw [o,List.append_assoc]
      · have state : (m.step c).state = a.next := by rw [one]
        have input : clean (m.step c).input = shift (clean c.input) a.input := by
          rw [one]; exact clean_move ..
        have work : clean (m.step c).work =
            shift {clean c.work with head := a.write} a.work := by
          rw [one]; exact clean_move ..
        rw [state,input,work] at r
        have pushed : (a.emit.toList.map (Sum.inl (β:=Bool))) =
            (a.emit.map Sum.inl).toList := by cases a.emit <;> rfl
        rw [List.map_append,pushed,List.append_assoc]
        exact .step ⟨some (mark m a.next),a.input,a.work,a.write,a.emit.map Sum.inl⟩ rfl r

def convert := machine (code m) (.inl false)

theorem emits {n k : ℕ} {bs : List Bool} {ys : List α}
    (h : m.emits n bs k ys) :
    (convert m).emits n bs (k+2) (framed ys) := by
  obtain ⟨xs,t,eq,le,r⟩ := simulate m k (m.init n bs) h.1
  have same : ys = xs := h.2.symm.trans eq
  subst ys
  have whole : Run (code m) (some (.inl false)) (clean (m.init n bs).input) (clean Tape.blank)
      none (clean (m.run n bs k).input) (clean (m.run n bs k).work) (framed xs) (t+1) :=
    .step ⟨some (Sum.inr m.start : State m),.stay,.stay,none,some (Sum.inr false : α ⊕ Bool)⟩ rfl r
  obtain ⟨_,_,ok⟩ := realize (code m) (.inl false) whole
    (m.init n bs).input Tape.blank [] rfl rfl
  change (convert m).run n bs (t+1) = _ at ok
  have short : (convert m).emits n bs (t+1) (framed xs) := by
    unfold Machine.emits
    rw [ok]
    refine ⟨rfl,?_⟩
    simp [cfg,Config.output]
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ le)
  change k+2 = t+1+j at ej
  rw [ej]
  exact (convert m).emits_more short j

end Frame

def Uniform.frame {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {output : ∀ n, X n → List α} (u : Uniform input output) :
    Uniform input (fun n z => Frame.framed (output n z)) where
  machine := Frame.convert u.machine
  time n := u.time n + 2
  polynomial := u.polynomial.add (Poly.const 2)
  generates n z := Frame.emits u.machine (u.generates n z)

end
end Frodo.Security.Simulation.UniformCircuit
