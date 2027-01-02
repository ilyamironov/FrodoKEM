import ReaderExprCore

/-! A right-associated disjunction first emits its operands in increasing
order. The OR nodes are then synthesized in decreasing order. Empty
operands still consume their designated wire positions. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {γ : Type} (g : Gates γ) {n : ℕ}

def orTable : Table := fun x y _ => x || y

def disj : List (Plan γ) → Plan γ
  | [] => bit g false
  | a::t => lut g orTable a (disj t) (bit g false)

def vector (es : Fin n → Plan γ) := disj g (List.ofFn es)

def stride (a : Plan γ) := 3*a.size+1

def start (es : Fin n → Plan γ) (k : ℕ) (j : Fin n) :=
  k + ((List.ofFn (fun i => stride (es i))).take j.val).sum

def before (es : Fin n → Plan γ) (k : ℕ) (j : Fin n) :=
  root (vector g es) k - (2*j.val+2)

def left (es : Fin n → Plan γ) (p : ℕ → ℕ) (s k : ℕ) (j : Fin n) :=
  (es j).run p s (start es k j)

def right (es : Fin n → Plan γ) (p : ℕ → ℕ) (s k : ℕ) (j : Fin n) :=
  let u := root (es j) (start es k j)
  let v := before g es k j
  (table g p u v (v+1) s orTable).reverse

theorem vector_size (es : Fin n → Plan γ) :
    (vector g es).size = (List.ofFn (fun i => (es i).size+1)).sum := by
  induction n with
  | zero => simp [vector,disj,bit]
  | succ n ih =>
    have h := ih (fun i => es i.succ)
    unfold vector at h ⊢
    rw [List.ofFn_succ,List.ofFn_succ,disj,List.sum_cons]
    simp only [lut,bit]
    omega

theorem start_zero (es : Fin (n+1) → Plan γ) (k : ℕ) : start es k 0 = k := by
  simp [start]

theorem start_succ (es : Fin (n+1) → Plan γ) (k : ℕ) (j : Fin n) :
    start es k j.succ = start (fun i => es i.succ) (root (es 0) k + 1) j := by
  unfold start
  rw [List.ofFn_succ,Fin.val_succ,List.take_succ_cons,List.sum_cons]
  simp only [stride,root]
  omega

theorem ends (es : Fin (n+1) → Plan γ) (k : ℕ) :
    root (vector g es) k =
      root (vector g (fun i => es i.succ)) (root (es 0) k + 1) + 2 := by
  simp only [root,vector_size,List.ofFn_succ,List.sum_cons]
  omega

theorem before_zero (es : Fin (n+1) → Plan γ) (k : ℕ) :
    before g es k 0 = root (vector g (fun i => es i.succ)) (root (es 0) k + 1) := by
  rw [before,ends]
  simp

theorem before_succ (es : Fin (n+1) → Plan γ) (k : ℕ) (j : Fin n) :
    before g es k j.succ = before g (fun i => es i.succ) (root (es 0) k + 1) j := by
  rw [before,before,ends,Fin.val_succ]
  omega

theorem vector_run (es : Fin n → Plan γ) (p : ℕ → ℕ) (s k : ℕ) :
    (vector g es).run p s k = (List.ofFn (left es p s k)).flatten ++
      (List.ofFn (right g es p s k)).flatten.reverse := by
  induction n generalizing k with
  | zero => simp [vector,disj,bit]
  | succ n ih =>
    let sub := fun i : Fin n => es i.succ
    let offset := root (es 0) k+1
    have first : vector g es = lut g orTable (es 0) (vector g sub) (bit g false) := by
      unfold vector
      rw [List.ofFn_succ,disj]
    have le : (fun i : Fin n => left es p s k i.succ) = left sub p s offset := by
      funext i
      rw [left,start_succ]
      rfl
    have ri : (fun i : Fin n => right g es p s k i.succ) = right g sub p s offset := by
      funext i
      simp only [right,start_succ,before_succ]
      rfl
    rw [first,List.ofFn_succ,List.ofFn_succ,le,ri,List.flatten_cons,List.flatten_cons,
      List.reverse_append]
    have step := ih sub offset
    simp only [left,right,start_zero,before_zero,lut,bit,Bool.false_eq_true,
      ite_false,List.append_nil,List.reverse_reverse,root,Nat.mul_zero,Nat.add_zero] at step ⊢
    simp only [sub,offset,root] at step ⊢
    rw [step]
    simp only [List.append_assoc]

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
