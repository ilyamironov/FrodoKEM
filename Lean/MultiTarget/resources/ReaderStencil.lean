import ReaderSequence

/-! Replace a gate by an instruction sequence selected by its finite
opcode and by equality tests on the indexed wires. The expansion is
allowed to be empty and to have different lengths for different gates. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 7500
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} {γ : Type}

inductive Offset where
  | zero | first | second | third | enable | temp

def Offset.get (width : ℕ) (g : Instruction γ) : Offset → ℕ
  | .zero => 0
  | .first => g.1
  | .second => g.2.1
  | .third => g.2.2.1
  | .enable => width
  | .temp => width+1

abbrev Stencil (γ : Type) := Offset × Offset × Offset × γ

def fill (width : ℕ) (g : Instruction γ) (s : Stencil γ) : Instruction γ :=
  (s.1.get width g,s.2.1.get width g,s.2.2.1.get width g,s.2.2.2)

def distinct (g : Instruction γ) : Bool :=
  decide (g.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.1 ∧ g.1 ≠ g.2.1)

def expand (rule : γ × Bool → List (Stencil γ)) (width : ℕ) (g : Instruction γ) :=
  (rule (g.2.2.2,distinct g)).map (fill width g)

def Read.different {f g : ∀ n, X n → List ℕ → ℕ} (a : Counter input d f) (b : Counter input d g) :
    Read input d (fun n x r => decide (f n x r ≠ g n x r)) :=
  (((Read.lt a b).pair (Read.lt b a)).map (fun t => t.1 || t.2)).congr (by
    intro n x r _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega)

namespace Indexed
variable {zero : γ} {v : SequenceAt γ X} {f : ∀ n, X n → List ℕ → ℕ}
    (a : Indexed input d zero v) (width : Counter input d f)

def offset (i : Offset) :
    Counter input (d+1) (fun n x r => i.get (f n x r.tail) (a.atPos n x r)) := by
  cases i with
  | zero => exact Counter.const 0
  | first => exact a.number .a
  | second => exact a.number .b
  | third => exact a.number .c
  | enable => exact width.weaken
  | temp => exact width.weaken.add (Counter.const 1)

def distinctAt : Read input (d+1) (fun n x r => distinct (a.atPos n x r)) :=
  let i := a.number .a
  let j := a.number .b
  let k := a.number .c
  (((Read.different i k).pair ((Read.different j k).pair (Read.different i j))).map
    (fun b => b.1 && (b.2.1 && b.2.2))).congr (by
      intro n x r _
      apply Bool.eq_iff_iff.mpr
      simp only [distinct,Part.project,Bool.and_eq_true,decide_eq_true_eq]
      exact and_congr decide_eq_true_iff
        (and_congr decide_eq_true_iff decide_eq_true_iff))

variable [Fintype γ]
def template (xs : List (Stencil γ)) :
    Indexed input (d+2) zero (fun n x r =>
      xs.map (fill (f n x r.tail.tail) (a.atPos n x r.tail))) := by
  induction xs with
  | nil => exact Indexed.nil
  | cons j xs ih =>
    exact (Indexed.single (a.offset width j.1).weaken
      (a.offset width j.2.1).weaken (a.offset width j.2.2.1).weaken
      (Read.const j.2.2.2)).append ih

def expandAt (rule : γ × Bool → List (Stencil γ)) :
    Indexed input (d+2) zero (fun n x r =>
      expand rule (f n x r.tail.tail) (a.atPos n x r.tail)) :=
  select (a.tagAt.pair a.distinctAt).weaken
    (arms:=fun b n x r => (rule b).map (fill (f n x r.tail.tail) (a.atPos n x r.tail)))
    (fun b => a.template width (rule b))
end Indexed
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
