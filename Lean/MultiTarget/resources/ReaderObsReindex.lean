import ReaderObsBind
import ReaderObsRotate

/-! Statically selected register omission and dynamic replacement of
the first register. This keeps enclosing loop variables available while
an inner reader uses its own local index. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {γ : Type} [Fintype γ] {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f h : ∀ n, X n → List ℕ → ℕ} {g : ∀ n, X n → List ℕ → γ}

def shifted (j : ℕ) (ctx : List ℕ) := ctx.drop j ++ ctx.take j

theorem shifted_succ (j : ℕ) (ctx : List ℕ) (e : j < ctx.length) :
    shifted j (rotated ctx) = shifted (j+1) ctx := by
  cases ctx with
  | nil => simp at e
  | cons k ctx =>
    have le : j ≤ ctx.length := Nat.le_of_lt_succ e
    change shifted j (ctx ++ [k]) = _
    simp only [shifted,List.drop_append_of_le_length le,List.take_append_of_le_length le,
      List.drop_succ_cons,List.take_succ_cons,List.append_assoc,List.singleton_append]

def Counter.shift (a : Counter input d f) (j : ℕ) (hj : j ≤ d) :
    Counter input d (fun n x ctx => f n x (shifted j ctx)) := by
  induction j with
  | zero => exact a.congr (by intros;simp [shifted])
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      exact (ih (by omega)).rotate.congr (by
        intro n x ctx e
        rw [shifted_succ j ctx (by omega)])

def Read.shift (a : Read input d g) (j : ℕ) (hj : j ≤ d) :
    Read input d (fun n x ctx => g n x (shifted j ctx)) := by
  induction j with
  | zero => exact a.congr (by intros;simp [shifted])
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      exact (ih (by omega)).rotate.congr (by
        intro n x ctx e
        rw [shifted_succ j ctx (by omega)])

theorem shift_skip (j : ℕ) (hj : j ≤ d) (ctx : List ℕ) (e : ctx.length = d+1) :
    shifted (d-j) (shifted j ctx).tail = ctx.take j ++ ctx.drop (j+1) := by
  obtain ⟨l,r,hl,eq⟩ := split_reg j ctx (by omega)
  have hr : r.length = d-j := by
    rw [eq,List.length_append,List.length_cons] at e
    omega
  rw [eq,← hl]
  simp only [shifted,List.drop_append_length,List.take_append_length,List.cons_append,
    List.tail_cons,← List.tail_drop]
  rw [hl,← hr,List.drop_append_length,List.take_append_length]

def Counter.skip (j : ℕ) (a : Counter input d f) (hj : j ≤ d) :
    Counter input (d+1) (fun n x ctx => f n x (ctx.take j ++ ctx.drop (j+1))) :=
  (((a.shift (d-j) (by omega)).weaken).shift j (by omega)).congr (by
    intro n x ctx e
    rw [shift_skip j hj ctx e])

def Read.skip (j : ℕ) (a : Read input d g) (hj : j ≤ d) :
    Read input (d+1) (fun n x ctx => g n x (ctx.take j ++ ctx.drop (j+1))) :=
  (((a.shift (d-j) (by omega)).weaken).shift j (by omega)).congr (by
    intro n x ctx e
    rw [shift_skip j hj ctx e])

def Counter.reindex (a : Counter input (d+1) f) (index : Counter input (d+1) h) :
    Counter input (d+1) (fun n x r => f n x (h n x r :: r.tail)) :=
  (index.bindCounter (a.skip 1 (by omega))).congr (by
    intro n x ctx _
    cases ctx <;> rfl)

def Read.reindex (a : Read input (d+1) g) (index : Counter input (d+1) h) :
    Read input (d+1) (fun n x r => g n x (h n x r :: r.tail)) :=
  (index.bindRead (a.skip 1 (by omega))).congr (by
    intro n x ctx _
    cases ctx <;> rfl)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
