import Polynomial
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-! A uniform circuit description comes from a single deterministic finite
control, with a read-only input tape, a binary work tape and a write-only
output. Each transition moves either tape head by at most one cell and
emits at most one symbol. Halting is explicit and independent of the
polynomial bound used to verify termination. -/
namespace Frodo.Security.Simulation.UniformCircuit

/-- On either tape, `none` is a blank. The list on the left is reversed.
The represented interval includes every cell ever visited. -/
structure Tape where
  left : List (Option Bool)
  head : Option Bool
  right : List (Option Bool)

namespace Tape

def blank : Tape := ⟨[],none,[]⟩

def load : List Bool → Tape
  | [] => blank
  | a :: xs => ⟨[],some a,xs.map some⟩

def cells (t : Tape) := t.left.length + 1 + t.right.length

theorem load_cells (xs : List Bool) : (load xs).cells ≤ xs.length + 1 := by
  cases xs <;> simp [load,blank,cells] ; omega

inductive Move where
  | left | stay | right

def move (t : Tape) : Move → Tape
  | .stay => t
  | .left => match t.left with
    | [] => ⟨[],none,t.head :: t.right⟩
    | l :: ls => ⟨ls,l,t.head :: t.right⟩
  | .right => match t.right with
    | [] => ⟨t.head :: t.left,none,[]⟩
    | r :: rs => ⟨t.head :: t.left,r,rs⟩

theorem move_cells (t : Tape) (m : Move) : (t.move m).cells ≤ t.cells + 1 := by
  rcases t with ⟨l,h,r⟩
  cases m <;> cases l <;> cases r <;> simp [move,cells] <;> omega

end Tape

variable {α : Type} [Fintype α] {q : ℕ}

structure Action (q : ℕ) (α : Type) where
  next : Option (Fin q)
  input : Tape.Move
  work : Tape.Move
  write : Option Bool
  emit : Option α

structure Machine (α : Type) [Fintype α] where
  states : ℕ
  start : Fin states
  delta : Fin states → Option Bool → Option Bool → Action states α

structure Config (q : ℕ) (α : Type) where
  state : Option (Fin q)
  input : Tape
  work : Tape
  rev : List α

/-- Minimum bits per output symbol. The symbol alphabet is fixed for
the family, even when it includes literals for a profile's ports. -/
def symbolWidth (α : Type) [Fintype α] := Nat.clog 2 (Fintype.card α)

theorem symbol_capacity (α : Type) [Fintype α] :
    Fintype.card α ≤ 2 ^ symbolWidth α :=
  Nat.le_pow_clog (by decide) _

namespace Config

def output (c : Config q α) := c.rev.reverse

/-- Reserve one control bit per state and halt, three bits per tape cell
(two for its symbol and one head marker), and a binary output
symbol plus an occupied marker at each output position. -/
def space (c : Config q α) :=
  (q+1) + 3*(c.input.cells+c.work.cells) + (symbolWidth α+1)*c.rev.length

end Config

namespace Machine
variable (m : Machine α)

/-- Size is unary, terminated by zero. The remaining bits are public data. -/
def init (n : ℕ) (xs : List Bool) : Config m.states α :=
  ⟨some m.start,Tape.load (List.replicate n true ++ false :: xs),Tape.blank,[]⟩

def step (c : Config m.states α) : Config m.states α :=
  match c.state with
  | none => c
  | some s =>
    let a := m.delta s c.input.head c.work.head
    ⟨a.next,c.input.move a.input,({c.work with head := a.write} : Tape).move a.work,
      a.emit.toList ++ c.rev⟩

theorem step_bound (c : Config m.states α) :
    (m.step c).input.cells ≤ c.input.cells + 1 ∧
    (m.step c).work.cells ≤ c.work.cells + 1 ∧
    (m.step c).rev.length ≤ c.rev.length + 1 := by
  unfold step
  split
  · simp
  · rename_i s _
    let a := m.delta s c.input.head c.work.head
    refine ⟨c.input.move_cells a.input, Tape.move_cells _ a.work, ?_⟩
    change (a.emit.toList ++ c.rev).length ≤ c.rev.length + 1
    cases a.emit <;> simp

def fromConfig : ℕ → Config m.states α → Config m.states α
  | 0, c => c
  | k+1, c => fromConfig k (m.step c)

def run (n : ℕ) (xs : List Bool) (k : ℕ) := m.fromConfig k (m.init n xs)

def emits (n : ℕ) (xs : List Bool) (k : ℕ) (out : List α) : Prop :=
  (m.run n xs k).state = none ∧ (m.run n xs k).output = out

theorem halted {c : Config m.states α} (h : c.state = none) (k : ℕ) :
    m.fromConfig k c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fromConfig, show m.step c = c by simp [step,h],ih]

theorem from_add (c : Config m.states α) (k l : ℕ) :
    m.fromConfig (k+l) c = m.fromConfig l (m.fromConfig k c) := by
  induction k generalizing c with
  | zero => simp [fromConfig]
  | succ k ih => rw [Nat.succ_add, fromConfig, fromConfig, ih]

theorem emits_more {n k : ℕ} {xs : List Bool} {out : List α}
    (h : m.emits n xs k out) (l : ℕ) : m.emits n xs (k+l) out := by
  have eq : m.run n xs (k+l) = m.run n xs k :=
    (m.from_add _ k l).trans (m.halted h.1 l)
  unfold emits
  rw [eq]
  exact h

theorem unique {n k l : ℕ} {xs : List Bool} {y z : List α}
    (hy : m.emits n xs k y) (hz : m.emits n xs l z) : y = z := by
  have eq := (m.emits_more hz k).2
  rw [Nat.add_comm l k] at eq
  exact (m.emits_more hy l).2.symm.trans eq

theorem from_bound (k : ℕ) (c : Config m.states α) :
    (m.fromConfig k c).input.cells ≤ c.input.cells + k ∧
    (m.fromConfig k c).work.cells ≤ c.work.cells + k ∧
    (m.fromConfig k c).rev.length ≤ c.rev.length + k := by
  induction k generalizing c with
  | zero => simp [fromConfig]
  | succ k ih =>
    rw [fromConfig]
    have h := m.step_bound c
    have b := ih (m.step c)
    omega

theorem emitted_length {n k : ℕ} {xs : List Bool} {out : List α}
    (h : m.emits n xs k out) : out.length ≤ k := by
  rw [← h.2,Config.output,List.length_reverse]
  simpa only [run,init,List.length_nil,Nat.zero_add] using (m.from_bound k (m.init n xs)).2.2

def space (n inputLen k : ℕ) : ℕ :=
  (m.states+1) + 3*(n+inputLen+3+2*k) + (symbolWidth α+1)*k

theorem space_mono {n i j k l : ℕ} (hi : i ≤ j) (hk : k ≤ l) :
    m.space n i k ≤ m.space n j l := by
  unfold space
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    (Nat.mul_le_mul_left _ hk)

theorem run_space (n : ℕ) (xs : List Bool) (k : ℕ) :
    (m.run n xs k).space ≤ m.space n xs.length k := by
  have h := m.from_bound k (m.init n xs)
  have b := Tape.load_cells (List.replicate n true ++ false :: xs)
  rw [List.length_append,List.length_replicate,List.length_cons] at b
  change _ ≤ _ ∧ _ ≤ Tape.blank.cells + k ∧ _ ≤ 0 + k at h
  rw [show Tape.blank.cells = 1 by rfl] at h
  unfold run Config.space space
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) (Nat.mul_le_mul_left _ ?_)
  · have h₀ : (m.init n xs).input.cells ≤ n + (xs.length+1) + 1 := b
    omega
  · omega

end Machine

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {output : ∀ n, X n → List α}

/-- One finite transition table works for every size and every public
input. The bound on running time is a proof parameter, never an input. -/
structure Uniform {α : Type} [Fintype α] {X : ℕ → Type}
    (input : ∀ n, X n → List Bool) (output : ∀ n, X n → List α) where
  machine : Machine α
  time : ℕ → ℕ
  polynomial : Poly time
  generates : ∀ n x, machine.emits n (input n x) (time n) (output n x)

namespace Uniform
variable (u : Uniform input output)

theorem length (n : ℕ) (x : X n) : (output n x).length ≤ u.time n :=
  u.machine.emitted_length (u.generates n x)

include u in
theorem output_poly (x : ∀ n, X n) : Poly (fun n => (output n (x n)).length) :=
  u.polynomial.of_le (fun n => u.length n (x n))

def space (n inputLen : ℕ) := u.machine.space n inputLen (u.time n)

theorem space_mono {n i j : ℕ} (hi : i ≤ j) : u.space n i ≤ u.space n j :=
  u.machine.space_mono hi le_rfl

theorem space_bound (n : ℕ) (x : X n) {i k : ℕ}
    (hi : (input n x).length ≤ i) (hk : k ≤ u.time n) :
    (u.machine.run n (input n x) k).space ≤ u.space n i :=
  (u.machine.run_space n (input n x) k).trans (u.machine.space_mono hi hk)

theorem space_poly {size : ℕ → ℕ} (h : Poly size) : Poly (fun n => u.space n (size n)) := by
  have pre := ((Poly.size.add h).add (Poly.const 3)).add ((Poly.const 2).mul u.polynomial)
  exact ((Poly.const (u.machine.states+1)).add ((Poly.const 3).mul pre)).add
    ((Poly.const (symbolWidth α+1)).mul u.polynomial)

end Uniform

/-- Emit the unary size string, stopping at the delimiter. All public data
after that delimiter are ignored. -/
def copySize : Machine Bool where
  states := 1
  start := 0
  delta := fun _ b _ =>
    if b = some true then ⟨some 0,.right,.stay,none,some true⟩
    else ⟨none,.stay,.stay,none,none⟩

private def copyCfg (n : ℕ) (xs : List Bool) (l : List (Option Bool)) (ys : List Bool) :
    Config copySize.states Bool :=
  ⟨some copySize.start,{Tape.load (List.replicate n true ++ false :: xs) with left := l},
    Tape.blank,ys⟩

private theorem copy_step (n : ℕ) (xs : List Bool) (l : List (Option Bool)) (ys : List Bool) :
    copySize.step (copyCfg (n+1) xs l ys) = copyCfg n xs (some true :: l) (true :: ys) := by
  cases n <;> simp [copySize, Machine.step, copyCfg, List.replicate_succ,
    Tape.load,Tape.move,Tape.blank]

private theorem copying (n : ℕ) (xs : List Bool) (l : List (Option Bool)) (ys : List Bool) :
    let c := copySize.fromConfig (n+1) (copyCfg n xs l ys)
    c.state = none ∧ c.output = ys.reverse ++ List.replicate n true := by
  induction n generalizing l ys with
  | zero => simp [Machine.fromConfig,copyCfg,Tape.load,Machine.step,copySize,Config.output]
  | succ n ih =>
    rw [Machine.fromConfig,copy_step]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.replicate_succ] using
      ih (some true :: l) (true :: ys)

theorem copy_emits (n : ℕ) (xs : List Bool) :
    copySize.emits n xs (n+1) (List.replicate n true) := by
  have h := copying n xs [] []
  have init : copyCfg n xs [] [] = copySize.init n xs := by
    cases n <;> simp [copyCfg,Machine.init,Tape.load,List.replicate_succ]
  simpa only [init, List.reverse_nil,List.nil_append, Machine.emits,Machine.run] using h

def unary (input : ∀ n, X n → List Bool) :
    Uniform input (fun n _ => List.replicate n true) where
  machine := copySize
  time n := n+1
  polynomial := Poly.size.add (Poly.const 1)
  generates n x := copy_emits n (input n x)

end Frodo.Security.Simulation.UniformCircuit
