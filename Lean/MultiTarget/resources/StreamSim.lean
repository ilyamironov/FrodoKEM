import StreamTape
import Mathlib.Data.Fintype.Prod

/-! Simulation of an arbitrary generator. Each virtual emit enters another
finite routine which can stream output or update the ambient stacks. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


variable {q : ℕ}

abbrev Heads (q : ℕ) := Option (Fin q) × Cell × Cell
def heads (c : Config q β) : Heads q := (c.state,c.input.head,c.work.head)
def tapes (c : Config q β) := sides c.input ++ sides c.work
def layout (c : Config q β) (r : Bits) := home (tapes c) r

def signal (cb : β → Box α Unit) : Option β → Box α Unit
  | none => done ()
  | some b => cb b

variable [Fintype β] (m : Machine β) (cb : β → Box α Unit)

def dispatch : Heads m.states → Box α (Heads m.states ⊕ Unit)
  | (none,_,_) => done (.inr ())
  | (some s,u,v) =>
    let a := m.delta s u v
    (travel 0 u a.input).bind fun x =>
    (travel 2 a.write a.work).bind fun y =>
    (signal cb a.emit).bind fun _ => done (.inl (a.next,x,y))

def sim (h : Heads m.states) : Box α Unit := loop (dispatch m cb) h

/-- The two tape moves together cost at most 6000 * (5*b + 8).
The callback uses at most 10000 * (b+1)^2, followed by one return. -/
def stepCost (b : ℕ) := 60000*(b+1)^2

theorem stepCost_poly {B : ℕ → ℕ} (hB : Poly B) :
    Poly (fun n => stepCost (B n)) :=
  (Poly.const 60000).mul ((hB.add (Poly.const 1)).pow 2)

theorem dispatch_ok (i : Tape) (c : Config m.states β) (s : Fin m.states)
    (hs : c.state = some s) (r v : Bits) (ys : List α) (B : ℕ)
    (hl : c.input.cells+c.work.cells+r.length ≤ B)
    (hb : (signal cb (m.delta s c.input.head c.work.head).emit).OK i
      (layout (m.step c) r) () i (layout (m.step c) v) ys (10000*(B+1)^2)) :
    (dispatch m cb (heads c)).OK i (layout c r) (.inl (heads (m.step c)))
      i (layout (m.step c) v) ys (stepCost B) := by
  let a := m.delta s c.input.head c.work.head
  let w := {c.work with head := a.write}
  let u := c.input.move a.input
  let t := w.move a.work
  have eq : m.step c = ⟨a.next,u,t,a.emit.toList ++ c.rev⟩ := by
    simp [Machine.step,hs,a,u,t,w]
  rw [eq] at hb ⊢
  have hu := travel_ok (α:=α) i [] c.input (bank (sides c.work) ++ r) a.input
  have hw := travel_ok (α:=α) i (sides u) w r a.work
  have ew : w.cells = c.work.cells := rfl
  have eu := c.input.move_cells a.input
  change u.cells ≤ _ at eu
  have h₁ := sides_len c.work
  have h₂ := sides_len u
  have sq : B+1 ≤ (B+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  simp only [layout,tapes,virtual,home,bank_app,List.append_assoc,show bank [] = [] from rfl,
    List.nil_append] at hu hw hb ⊢
  rw [heads,hs,dispatch]
  apply chain hu
  · apply first hw
    rw [← List.append_nil ys]
    exact seq hb (done_ok _ _ _)
  · simp only [travelCost,stepCost,List.length_append,List.length_nil,ew,
      show bank [] = [] from rfl,show (sides u).length = 2 from rfl]
    omega

theorem sim_ok (i : Tape) (f : β → List α) (aux : List β → Bits) (K B : ℕ)
    (size : ∀ xs, xs.length ≤ K → (aux xs).length ≤ B)
    (out : ∀ (b : β) (xs : List β) (p : List Bits), xs.length < K →
      p.length = 4 → (bank p).length ≤ 4*B →
      (cb b).OK i (home p (aux xs)) () i (home p (aux (b::xs))) (f b) (10000*(2*B+1)^2))
    (c : Config m.states β) (k : ℕ)
    (en : c.input.cells+c.work.cells+2*k ≤ B) (len : c.rev.length+k ≤ K)
    (halt : (m.fromConfig k c).state = none) :
    ∃ ys, (m.fromConfig k c).output = c.output ++ ys ∧
      (sim m cb (heads c)).OK i (layout c (aux c.rev)) ()
        i (layout (m.fromConfig k c) (aux (m.fromConfig k c).rev)) (ys.flatMap f)
        (k*stepCost (2*B)+1) := by
  induction k generalizing c with
  | zero =>
    change c.state = none at halt
    refine ⟨[], (List.append_nil _).symm, ?_⟩
    rw [Nat.zero_mul,heads,halt]
    exact stop _ (done_ok _ _ _)
  | succ k ih =>
    cases hs : c.state with
    | none =>
      rw [m.halted hs]
      refine ⟨[], (List.append_nil _).symm, ?_⟩
      rw [heads,hs]
      exact (stop (dispatch m cb) (s:=(none,c.input.head,c.work.head)) (done_ok _ _ _)).weaken
        (by omega)
    | some s =>
      have hb := m.step_bound c
      have en' : (m.step c).input.cells + (m.step c).work.cells + 2*k ≤ B := by omega
      obtain ⟨ys,eq,h⟩ := ih (m.step c) en' (by omega) halt
      let a := m.delta s c.input.head c.work.head
      have rev : (m.step c).rev = a.emit.toList ++ c.rev := by simp [Machine.step,hs,a]
      refine ⟨a.emit.toList ++ ys, ?_, ?_⟩
      · rw [Machine.fromConfig,eq]
        unfold Config.output
        rw [rev,List.reverse_append,List.append_assoc]
        cases a.emit <;> rfl
      have step : (signal cb a.emit).OK i (layout (m.step c) (aux c.rev)) ()
          i (layout (m.step c) (aux (m.step c).rev)) (a.emit.toList.flatMap f) (10000*(2*B+1)^2) := by
        rw [rev]
        cases a.emit with
        | none => exact (done_ok _ _ _).weaken (Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))
        | some b =>
          simp only [Option.toList,List.flatMap_cons,List.flatMap_nil,List.append_nil]
          apply out b c.rev (tapes (m.step c)) (by omega) rfl
          rw [tapes,bank_app,List.length_append]
          have := sides_len (m.step c).input
          have := sides_len (m.step c).work
          omega
      have h₁ := size c.rev (by omega)
      have d := dispatch_ok m cb i c s hs (aux c.rev) (aux (m.step c).rev)
        (a.emit.toList.flatMap f) (2*B) (by omega) step
      rw [List.flatMap_append,Nat.succ_mul,Nat.add_right_comm,Nat.add_comm _ (stepCost _)]
      exact again (dispatch m cb) d h

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
