import ReaderGuardRows

/-! The first two layers load the public data and initialize the cursor
banks. Each following layer takes one source opcode. Its record width
is determined by the number of later opcodes, which can depend on the
packet. An out-of-range lookup selects a zero-cost empty layer. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {γ α : Type} {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {d : ℕ} {zero : γ}

def replay (step : ℕ → α → Layer γ) : List α → List (Layer γ)
  | [] => []
  | x::xs => step xs.length x :: replay step xs

theorem replay_length (step : ℕ → α → Layer γ) (xs : List α) :
    (replay step xs).length = xs.length := by
  induction xs <;> simp [replay, *]

def pick (step : ℕ → α → Layer γ) (k : ℕ) (y : Option α) :=
  match y with
  | none => blank
  | some x => step k x

theorem get_replay (step : ℕ → α → Layer γ) (xs : List α) (i : ℕ) :
    get (replay step xs) i = pick step (xs.length-1-i) xs[i]? := by
  induction xs generalizing i with
  | nil => simp [get,replay,pick]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change get (replay step xs) i = _
      rw [ih,List.length_cons,List.getElem?_cons_succ,
        show xs.length+1-1-(i+1)=xs.length-1-i by omega]

def offset (r : List ℕ) := atReg 1 r - 2

def pending (n : ℕ) (r : List ℕ) := n-1-offset r

def program (front init : Layer γ) (step : ℕ → α → Layer γ) (xs : List α) :=
  front :: init :: replay step xs

theorem program_at (front init : Layer γ) (step : ℕ → α → Layer γ) (xs : List α) (r : List ℕ) :
    get (program front init step xs) (atReg 1 r) =
      if decide (atReg 1 r < 1) then front else if decide (atReg 1 r < 2) then init
      else pick step (pending xs.length r) xs[offset r]? := by
  unfold pending offset
  rcases atReg 1 r with _|_|i
  · rfl
  · rfl
  · exact get_replay step xs i

def opcodeIndex : Counter input (d+2) (fun _ _ r => offset r) :=
  (Counter.reg ⟨1,by omega⟩).sub (Counter.const 2)

def remaining {f : Register X} (count : Counter input d f) :
    Counter input (d+2) (fun n x r => pending (f n x r.tail.tail) r) :=
  (count.weaken.weaken.sub (Counter.const 1)).sub opcodeIndex

variable [Fintype α]

def present (v : Option α) : ℕ := if v.isSome then 1 else 0

theorem count_present (xs : List α) (k : ℕ) (h : xs.length ≤ k) :
    (List.ofFn (fun j : Fin k => present xs[j.val]?)).sum = xs.length := by
  induction k generalizing xs with
  | zero => simp at h; subst xs; simp
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons]
    cases xs with
    | nil =>
      simp [present]
    | cons y ys =>
      rw [List.length_cons] at h
      simp only [Fin.val_succ,List.getElem?_cons_succ,ih ys (Nat.le_of_succ_le_succ h),
        Fin.val_zero,List.getElem?_cons_zero,List.length_cons]
      exact Nat.add_comm 1 _

def sourceLength {f : Register X} {ops : ∀ n, X n → List ℕ → List α}
    (bound : Counter input d f) (h : ∀ n x r, (ops n x r).length ≤ f n x r)
    (read : Read input (d+2)
      (fun n x r => (ops n x r.tail.tail)[atReg 1 r]?)) :
    Counter input d (fun n x r => (ops n x r).length) :=
  (bound.sum (read.counter present)).congr (fun n x r _ => count_present _ _ (h n x r))

variable {pre init last : Final γ X} {ops : ∀ n, X n → List ℕ → List α}
    {step : ∀ n, X n → List ℕ → ℕ → α → Layer γ}

def programReader
    (count : Counter input d (fun n x r => (ops n x r).length))
    (fetch : Read input (d+2) (fun n x r => (ops n x r.tail.tail)[offset r]?))
    (first : Row input (d+2) zero (fun n x r => pre n x r.tail.tail))
    (start : Row input (d+2) zero (fun n x r => init n x r.tail.tail))
    (advance : ∀ op, Row input (d+2) zero (fun n x r =>
      step n x r.tail.tail (pending (ops n x r.tail.tail).length r) op))
    (finish : Row input d zero last) :
    Reader input d zero (fun n x r =>
      program (pre n x r) (init n x r) (step n x r) (ops n x r)) last := by
  let i := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let body := Row.select (zero:=zero) fetch (arms:=fun v n x r =>
    pick (step n x r.tail.tail) (pending (ops n x r.tail.tail).length r) v) (by
      intro v
      cases v with
      | none => exact Row.empty
      | some op => exact advance op)
  let row := Row.choose (Read.lt i (Counter.const 1)) first
    (Row.choose (Read.lt i (Counter.const 2)) start body)
  apply Row.reader _ _ finish
  · exact (count.add (Counter.const 2)).congr (by
      intros; simp only [program,List.length_cons,replay_length])
  · exact row.congr (fun n x r _ => (program_at _ _ _ _ r).symm)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers
