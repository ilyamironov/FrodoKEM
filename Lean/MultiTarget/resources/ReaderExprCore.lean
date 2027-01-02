import ReaderFlatten
import Mathlib.Data.Fintype.Pi

/-! Indexed postorder emission. The source wire numbers are supplied
by the formula operands. Temporary addresses depend on a separate
reader so a subexpression can be moved to any point of its caller's
scratch bank. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {γ : Type}

abbrev Table := Bool → Bool → Bool → Bool

inductive Pin where
  | zero | a | b | c | target | scratch

abbrev Step (γ : Type) := Pin × Pin × Pin × γ

structure Gates (γ : Type) where
  flip : γ
  copy : γ
  rules : Table → List (Step γ)

def addr (p : ℕ → ℕ) (u v w s : ℕ) : Pin → ℕ
  | .zero => 0
  | .a => p u
  | .b => p v
  | .c => p w
  | .target => p (w+1)
  | .scratch => p s

def place (p : ℕ → ℕ) (u v w s : ℕ) (t : Step γ) : Instruction γ :=
  (addr p u v w s t.1,addr p u v w s t.2.1,addr p u v w s t.2.2.1,t.2.2.2)

def table (g : Gates γ) (p : ℕ → ℕ) (u v w s : ℕ) (f : Table) :=
  (g.rules f).map (place p u v w s)

structure Plan (γ : Type) where
  size : ℕ
  run : (ℕ → ℕ) → ℕ → ℕ → List (Instruction γ)

def leaf (g : Gates γ) (i : ℕ) : Plan γ :=
  ⟨0,fun p _ k => [(i,p k,0,g.copy)]⟩

def bit (g : Gates γ) (v : Bool) : Plan γ :=
  ⟨0,fun p _ k => if v then [(p k,0,0,g.flip)] else []⟩

def root (e : Plan γ) (k : ℕ) := k + 3 * e.size

def lut (g : Gates γ) (f : Table) (a b c : Plan γ) : Plan γ :=
  ⟨a.size+b.size+c.size+1,fun p s k =>
    let u := root a k
    let v := root b (u+1)
    let w := root c (v+1)
    a.run p s k ++ b.run p s (u+1) ++ c.run p s (v+1) ++ table g p u v w s f⟩

def finish (g : Gates γ) (rev : γ → γ) (e : Plan γ) (p : ℕ → ℕ) (dst : ℕ) :=
  let xs := e.run p (3*e.size+1) 0
  xs ++ [(p (root e 0),dst,0,g.copy)] ++ xs.reverse.map (Indexed.replace rev)

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}

abbrev Scratch (input : ∀ n, X n → List Bool) (d : ℕ)
    (p : ∀ n, X n → List ℕ → ℕ → ℕ) :=
  Counter input (d+1) (fun n x r => p n x r.tail (atReg 0 r))

variable {p : ∀ n, X n → List ℕ → ℕ → ℕ} {u v w s k : ∀ n, X n → List ℕ → ℕ}

def readPos (b : Scratch input d p) (i : Counter input d k) :
    Counter input d (fun n x r => p n x r (k n x r)) := i.bindCounter b

def widen (b : Scratch input d p) :
    Scratch input (d+2) (fun n x r => p n x (r.drop 2)) :=
  ((b.skip 1 (by omega)).skip 1 (by omega)).congr (by
    intro n x r h
    match r with
    | _::_::_::_ => rfl
    | [] | [_] | [_,_] => simp at h)

structure Scanned (input : ∀ n, X n → List Bool) (d : ℕ) (zero : γ)
    (e : ∀ n, X n → List ℕ → Plan γ) where
  size : Counter input d (fun n x r => (e n x r).size)
  generate : ∀ {p : ∀ n, X n → List ℕ → ℕ → ℕ} {s k : ∀ n, X n → List ℕ → ℕ},
    Scratch input d p → Counter input d s → Counter input d k →
    Indexed input d zero (fun n x r => (e n x r).run (p n x r) (s n x r) (k n x r))

variable {zero : γ} {e a b c : ∀ n, X n → List ℕ → Plan γ}

def Scanned.congr (l : Scanned input d zero a)
    (h : ∀ n x r, r.length = d → a n x r = b n x r) : Scanned input d zero b :=
  ⟨l.size.congr (fun n x r hr => congrArg Plan.size (h n x r hr)),
    fun pos cap start => (l.generate pos cap start).congr (by
      intro n x r hr
      rw [h n x r hr])⟩

def Scanned.root (l : Scanned input d zero a) (start : Counter input d k) :
    Counter input d (fun n x r => Formula.root (a n x r) (k n x r)) :=
  start.add ((Counter.const 3).mul l.size)

def readAddr (pos : Scratch input d p) (i : Counter input d u) (j : Counter input d v)
    (l : Counter input d w) (cap : Counter input d s) (t : Pin) :
    Counter input d (fun n x r => addr (p n x r) (u n x r) (v n x r) (w n x r) (s n x r) t) := by
  cases t
  · exact Counter.const 0
  · exact readPos pos i
  · exact readPos pos j
  · exact readPos pos l
  · exact readPos pos (l.add (Counter.const 1))
  · exact readPos pos cap

variable [Fintype γ] (g : Gates γ)

def readSteps (pos : Scratch input d p) (i : Counter input d u) (j : Counter input d v)
    (l : Counter input d w) (cap : Counter input d s) (xs : List (Step γ)) :
    Indexed input d zero (fun n x r =>
      xs.map (place (p n x r) (u n x r) (v n x r) (w n x r) (s n x r))) := by
  induction xs with
  | nil => exact Indexed.nil
  | cons t xs ih =>
    let m := readAddr pos i j l cap
    exact (Indexed.single (m t.1) (m t.2.1) (m t.2.2.1) (Read.const t.2.2.2)).append ih

def readTable (pos : Scratch input d p) (i : Counter input d u) (j : Counter input d v)
    (l : Counter input d w) (cap : Counter input d s) {f : ∀ n, X n → List ℕ → Table}
    (truth : Read input d f) :
    Indexed input d zero (fun n x r =>
      table g (p n x r) (u n x r) (v n x r) (w n x r) (s n x r) (f n x r)) :=
  Indexed.select (arms:=fun t n x r =>
    table g (p n x r) (u n x r) (v n x r) (w n x r) (s n x r) t) truth
    (fun t => readSteps pos i j l cap (g.rules t))

def Scanned.leaf (i : Counter input d k) :
    Scanned input d zero (fun n x r => Formula.leaf g (k n x r)) where
  size := Counter.const 0
  generate pos _ start :=
    Indexed.single i (readPos pos start) (Counter.const 0) (Read.const g.copy)

def Scanned.bit {t : ∀ n, X n → List ℕ → Bool} (test : Read input d t) :
    Scanned input d zero (fun n x r => Formula.bit g (t n x r)) where
  size := Counter.const 0
  generate pos _ start := Indexed.choose test
    (Indexed.single (readPos pos start) (Counter.const 0) (Counter.const 0) (Read.const g.flip))
    Indexed.nil

def Scanned.lut {f : ∀ n, X n → List ℕ → Table} (truth : Read input d f)
    (x : Scanned input d zero a) (y : Scanned input d zero b) (z : Scanned input d zero c) :
    Scanned input d zero (fun n t r => Formula.lut g (f n t r) (a n t r) (b n t r) (c n t r)) where
  size := ((x.size.add y.size).add z.size).add (Counter.const 1)
  generate pos cap start :=
    let u := x.root start
    let v := y.root (u.add (Counter.const 1))
    let w := z.root (v.add (Counter.const 1))
    let left := x.generate pos cap start
    let mid := y.generate pos cap (u.add (Counter.const 1))
    let right := z.generate pos cap (v.add (Counter.const 1))
    ((left.append mid).append right).append (readTable g pos u v w cap truth)

def Scanned.select {δ : Type} [Fintype δ] {t : ∀ n, X n → List ℕ → δ}
    (test : Read input d t) {arms : δ → ∀ n, X n → List ℕ → Plan γ}
    (branch : ∀ b, Scanned input d zero (arms b)) :
    Scanned input d zero (fun n x r => arms (t n x r) n x r) where
  size := test.branchCounter (body:=fun b n x r => (arms b n x r).size) (fun b => (branch b).size)
  generate {p s k} pos cap start :=
    Indexed.select (arms:=fun b n x r => (arms b n x r).run (p n x r) (s n x r) (k n x r))
      test (fun b => (branch b).generate pos cap start)

def Scanned.finish (l : Scanned input d zero e) (pos : Scratch input d p)
    (dst : Counter input d k) (rev : γ → γ) (hre : rev zero = zero) :
    Indexed input d zero (fun n x r => Formula.finish g rev (e n x r) (p n x r) (k n x r)) :=
  let src := l.root (Counter.const 0)
  let front := l.generate pos (((Counter.const 3).mul l.size).add (Counter.const 1)) (Counter.const 0)
  let write := Indexed.single (zero:=zero) (readPos pos src) dst (Counter.const 0) (Read.const g.copy)
  (front.append write).append (front.reverse.retag rev hre)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula
