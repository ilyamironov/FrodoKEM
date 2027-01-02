import Mathlib.Data.Fintype.BigOperators
import StreamOfFn
import StreamAccess

/-! Binary script accounting. The count refers to the concrete compiled
finite table. Every copy of a branch is charged, including unreachable
branches. The repeated body of a loop is charged twice (one branch per
nonblank symbol), independently of its trip count. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace Box
variable {γ δ : Type}

def states (p : Box Bool γ) := @Fintype.card p.State p.finite

theorem states_bind [Fintype γ] (p : Box Bool γ) (q : γ → Box Bool δ) :
    (p.bind q).states = p.states + ∑ z, (q z).states := by
  let := p.finite
  let : ∀ z, Fintype (q z).State := fun z => (q z).finite
  change Fintype.card (p.State ⊕ (Σ z, (q z).State)) = _
  rw [Fintype.card_sum, Fintype.card_sigma]
  rfl

theorem states_seq (p : Box Bool Unit) (q : Unit → Box Bool δ) :
    (p.bind q).states = p.states + (q ()).states := by
  rw [states_bind, Fintype.sum_unique]

theorem states_loop [Fintype γ] (p : γ → Box Bool (γ ⊕ δ)) (z : γ) :
    (loop p z).states = ∑ a, (p a).states := by
  let : ∀ a, Fintype (p a).State := fun a => (p a).finite
  change Fintype.card (Σ a, (p a).State) = _
  rw [Fintype.card_sigma]
  rfl

@[simp] theorem states_one (f : Cell → Cell → Tick Bool γ) :
    (one f).states = 1 := Fintype.card_unit
@[simp] theorem states_done (x : γ) : (done (α:=Bool) x).states = 1 := states_one _
@[simp] theorem states_write (x : Bool) : (write x).states = 1 := states_one _

def travelCap (j : ℕ) := Finset.univ.sup fun a : Cell =>
  (travel (α:=Bool) j a .left).states + (travel (α:=Bool) j a .right).states + 1

theorem travel_le (j : ℕ) (a : Cell) (v : Tape.Move) :
    (travel (α:=Bool) j a v).states ≤ travelCap j := by
  apply le_trans _ (Finset.le_sup (f:=fun a : Cell =>
    (travel (α:=Bool) j a .left).states + (travel (α:=Bool) j a .right).states + 1)
    (Finset.mem_univ a))
  cases v with
  | left => omega
  | right => omega
  | stay => rw [travel,states_done];omega

def dispatchCap (s : ℕ) :=
  travelCap 0 + 3 * (travelCap 2 + 3 * ((many (α:=Bool) 4 s).states + 2))

theorem sum_le {γ : Type} [Fintype γ] (f : γ → ℕ) (k : ℕ) (le : ∀ x, f x ≤ k) :
    ∑ x, f x ≤ Fintype.card γ * k := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=f) (g:=fun _ => k) (fun i _ => le i)

theorem dispatch_le (m : Machine Bool) (s : ℕ) (h : Heads m.states) :
    (dispatch m (fun _ => many (α:=Bool) 4 s) h).states ≤ dispatchCap s := by
  rcases h with ⟨_|j,a,b⟩
  · rw [dispatch,states_done]
    unfold dispatchCap; omega
  rw [dispatch,states_bind]
  have h3 : Fintype.card Cell = 3 := by decide
  apply Nat.add_le_add (travel_le 0 a _)
  rw [← h3]
  apply sum_le
  intro x
  rw [states_bind]
  apply Nat.add_le_add (travel_le 2 _ _)
  apply sum_le
  intro y
  rw [states_seq,states_done]
  cases (m.delta j a b).emit <;> simp only [signal,states_done] <;> omega

def sizeCap (N s : ℕ) :=
  2*(add (α:=Bool) 0 false).states + (prepare (α:=Bool)).states +
    3*((N+1)*9*dispatchCap s + (clear (α:=Bool) 4).states)

theorem findSize_le (m : Machine Bool) (s : ℕ) :
    (findSize (α:=Bool) m s).states ≤ sizeCap m.states s := by
  have h3 : Fintype.card Cell = 3 := by decide
  have h9 : Fintype.card (Heads m.states) = (m.states+1)*9 := by
    simp only [Heads,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
  unfold sizeCap
  rw [two_mul,Nat.add_assoc,Nat.add_assoc,findSize,states_seq,states_seq,states_bind,← h3]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply sum_le
  intro h
  rw [execute,states_seq,sim,states_loop,← h9]
  exact Nat.add_le_add_right (sum_le _ _ (dispatch_le m s)) _

end Box
open Box

namespace Script
variable {X : ℕ → Type} {input : ∀ n, X n → Bits}
    {word text : ∀ n, X n → List ℕ → Bits} {d : ℕ}

def states (p : Script input d word) := p.program.states

theorem uniform_states (p : Script input 0 word) :
    p.uniform.machine.states = p.states := rfl

theorem append_states (p : Script input d word) (q : Script input d text) :
    (p.append q).states = p.states + q.states := states_seq _ _

theorem fixed_states (l : Bits) :
    (fixed (input:=input) (d:=d) l).states = l.length+1 := by
  induction l with
  | nil => exact states_done ()
  | cons x l ih =>
    rw [fixed,append_states,ih,List.length_cons]
    change (write x).states + _ = _
    rw [states_write]; omega

theorem fixed_time (l : Bits) (n R : ℕ) :
    (fixed (input:=input) (d:=d) l).time n R = l.length+1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [fixed,List.length_cons]
    change 1 + (fixed (input:=input) (d:=d) l).time n R = _
    omega

def loopStates (cnt body : ℕ) :=
  cnt + ((Box.add (α:=Bool) 1 false).states +
    ((pop (α:=Bool) 0).states + ((pull (α:=Bool) 0).states + 2*((erase (α:=Bool)).states+1) +
      2*(body + ((Box.push (α:=Bool) 1 true).states+1)))))

theorem forCounter_states {v : ∀ n, X n → List ℕ → ℕ}
    (c : Counter input d v) (b : Script input (d+2) word) :
    (forCounter c b).states = loopStates (c.program (α:=Bool)).states b.states := by
  unfold states forCounter loopStates
  simp only [states_loop,Fintype.sum_unique,step,states_bind]
  simp only [Fintype.sum_option, Fintype.sum_bool, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ite_false, ite_true, states_bind, Fintype.sum_unique, states_done]
  omega

def loopTime (k R body : ℕ) :=
  let B := loopSize k R
  k + (100*(B+1) + (k*loopCost B body + cleanup B))

theorem forCounter_time {v : ∀ n, X n → List ℕ → ℕ}
    (c : Counter input d v) (b : Script input (d+2) word) (n R : ℕ) :
    (forCounter c b).time n R =
      loopTime (c.time n R) R (b.time n (loopSize (c.time n R) R)) := rfl

end Script
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
