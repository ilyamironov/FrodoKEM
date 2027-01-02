import ReaderFlatten

/-! A stack of reversible layers. Each nonterminal layer is executed
once, its result is retained in a middle bank, and its inverse executes
after the suffix. Scratch and middle banks form disjoint consecutive
intervals in the same order as the nested sum of the hardware rooms. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {γ : Type}

namespace Layers

structure Layer (γ : Type) where
  gates : ℕ
  bits : ℕ
  cells : ℕ
  emit : ℕ → ℕ → ℕ → List (Instruction γ)

def blank : Layer γ := ⟨0,0,0,fun _ _ _ => []⟩

def get (xs : List (Layer γ)) (i : ℕ) := (xs[i]?).getD blank

def Layer.span (a : Layer γ) := a.bits + a.cells

/-- The entire scratch requirement of a stack, including retained outputs. -/
def bits (xs : List (Layer γ)) (last : Layer γ) := (xs.map Layer.span).sum + last.bits

/-- Gate budget, which need not equal the length of the emitted list. -/
def gates (xs : List (Layer γ)) (last : Layer γ) := 2*(xs.map Layer.gates).sum + last.gates

theorem bits_cons (l : Layer γ) (xs : List (Layer γ)) (last : Layer γ) :
    bits (l::xs) last = l.bits + (l.cells + bits xs last) := by
  simp only [bits,Layer.span,List.map_cons,List.sum_cons]
  omega

theorem gates_cons (l : Layer γ) (xs : List (Layer γ)) (last : Layer γ) :
    gates (l::xs) last = l.gates + gates xs last + l.gates := by
  simp only [gates,List.map_cons,List.sum_cons]
  omega

def scratch (xs : List (Layer γ)) (base i : ℕ) :=
  base + ((xs.map Layer.span).take i).sum

def source (xs : List (Layer γ)) (src base i : ℕ) :=
  if 0 < i then scratch xs base i - (get xs (i-1)).cells else src

def target (xs : List (Layer γ)) (base i : ℕ) :=
  scratch xs base i + (get xs i).bits

theorem scratch_succ (l : Layer γ) (xs : List (Layer γ)) (base i : ℕ) :
    scratch (l::xs) base (i+1) = scratch xs (base+l.bits+l.cells) i := by
  simp only [scratch,List.map_cons,List.take_succ_cons,List.sum_cons,Layer.span]
  omega

theorem source_succ (l : Layer γ) (xs : List (Layer γ)) (src base i : ℕ) :
    source (l::xs) src base (i+1) =
      source xs (base+l.bits) (base+l.bits+l.cells) i := by
  cases i with
  | zero =>
    simp [source,scratch,Layer.span,get]
    omega
  | succ i =>
    simp [source,scratch_succ,get]

theorem target_succ (l : Layer γ) (xs : List (Layer γ)) (base i : ℕ) :
    target (l::xs) base (i+1) = target xs (base+l.bits+l.cells) i := by
  simp [target,scratch_succ,get]

theorem scratch_step (xs : List (Layer γ)) (base i : ℕ) (h : i < xs.length) :
    target xs base i + (get xs i).cells = scratch xs base (i+1) := by
  simp only [target,scratch,get,List.getElem?_eq_getElem h,Option.getD_some]
  rw [List.take_succ_eq_append_getElem (i:=i) (l:=xs.map Layer.span) (by simpa using h),
    List.sum_append,List.sum_singleton,List.getElem_map,Layer.span]
  omega

theorem source_step (xs : List (Layer γ)) (src base i : ℕ) (h : i < xs.length) :
    source xs src base (i+1) = target xs base i := by
  simp only [source,Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel,← scratch_step xs base i h]

theorem scratch_end (xs : List (Layer γ)) (last : Layer γ) (base : ℕ) :
    scratch xs base xs.length + last.bits = base + bits xs last := by
  rw [scratch,bits,List.take_of_length_le (by simp),Nat.add_assoc]

def issue (xs : List (Layer γ)) (src base i : ℕ) :=
  (get xs i).emit (source xs src base i) (target xs base i) (scratch xs base i)

def forward (xs : List (Layer γ)) (src base : ℕ) :=
  (List.ofFn (fun j : Fin xs.length => issue xs src base j.val)).flatten

def finish (xs : List (Layer γ)) (last : Layer γ) (src dst base : ℕ) :=
  last.emit (source xs src base xs.length) dst (scratch xs base xs.length)

def backward (inv : γ → γ) (ops : List (Instruction γ)) := ops.reverse.map (Indexed.replace inv)

theorem forward_cons (l : Layer γ) (xs : List (Layer γ)) (src base : ℕ) :
    forward (l::xs) src base =
      l.emit src (base+l.bits) base ++ forward xs (base+l.bits) (base+l.bits+l.cells) := by
  unfold forward
  rw [List.length_cons,List.ofFn_succ,List.flatten_cons]
  have head : issue (l::xs) src base 0 = l.emit src (base+l.bits) base := by
    simp [issue,source,target,get,scratch]
  have tail (i : ℕ) : issue (l::xs) src base (i+1) =
      issue xs (base+l.bits) (base+l.bits+l.cells) i := by
    simp [issue,source_succ,target_succ,scratch_succ,get]
  simp only [Fin.val_zero,Fin.val_succ,head,tail]

def run (inv : γ → γ) (last : Layer γ) (src dst base : ℕ) :
    List (Layer γ) → List (Instruction γ)
  | [] => last.emit src dst base
  | l::xs =>
    let row := l.emit src (base+l.bits) base
    row ++ run inv last (base+l.bits) dst (base+l.bits+l.cells) xs ++ backward inv row

theorem unroll (inv : γ → γ) (last : Layer γ) (src dst base : ℕ) (xs : List (Layer γ)) :
    run inv last src dst base xs =
      forward xs src base ++ finish xs last src dst base ++ backward inv (forward xs src base) := by
  induction xs generalizing src base with
  | nil => simp [run,forward,finish,source,scratch,backward]
  | cons l xs ih =>
    rw [run,ih,forward_cons]
    simp only [finish,List.length_cons,source_succ,scratch_succ,backward,List.reverse_append,
      List.map_append,List.append_assoc]

end Layers
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
