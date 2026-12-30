import QCompactOps

/-! Commands and reversible updates for the adaptive controller. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}

inductive Command (p : Profile) (w u : ℕ) where
  | idle
  | gate (l : Local (Frame p) (w+1))
  | expand
  | transform
  | observe (i : Fin (w+1))
  | challenge (i : Fin u)
  | submit (i : Fin u) (ct : Cipher p)

def dispatch (r : Cursors p w u) (op : Opcode p) : Command p w u :=
  if r.skip then .idle else
  match op with
  | .x => .gate (.x r.target)
  | .cx => .gate (.cx r.left r.target)
  | .ccx => .gate (.ccx r.left r.right r.target)
  | .had => .gate (.had r.target)
  | .t => .gate (.t r.target)
  | .tdg => .gate (.tdg r.target)
  | .read v => .gate (.read v r.target)
  | .swap v v' => .gate (.swap v v' r.target)
  | .expand => .expand
  | .transform => .transform
  | .observe => .observe r.target
  | .challenge => .challenge r.user
  | .decap ct => .submit r.user ct
  | .submit => .submit r.user (ciphertext r.latch)
  | .load i => if r.reply i then .gate (.x r.target) else .idle
  | _ => .idle

open Compact
variable [NeZero u]

def readHot {n : ℕ} [NeZero n] (xs : Fin n → Bool) :=
  (List.finRange n).foldr (fun i old => if xs i then i else old) (0 : Fin n)

theorem read_ok {n : ℕ} [NeZero n] (i : Fin n) :
    readHot (fun j => decide (j = i)) = i := by
  have aux (xs : List (Fin n)) (hx : i ∈ xs) :
      xs.foldr (fun j old => if decide (j = i) then j else old) (0 : Fin n) = i := by
    induction xs with
    | nil => simp at hx
    | cons j xs ih =>
      by_cases e : j = i
      · simp [e]
      · rw [List.foldr_cons,ite_eq_right (by simp [e])]
        exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
  exact aux _ (by simp)

def recover (x : Line p w u) : Cursors p w u :=
  ⟨readHot fun j => x (.target j), readHot fun j => x (.left j),
   readHot fun j => x (.right j), readHot fun j => x (.user j),
   fun j => x (.reply j), x .skip, fun j => x (.latch j)⟩

theorem recover_ok (r : Cursors p w u) : recover (bits r) = r := by
  simp only [recover,bits,read_ok]

structure Layer (p : Profile) (w u : ℕ) where
  action : Opcode p
  advance : Ops p w u

def lower (op : Opcode p) : Layer p w u := ⟨op,ops w u op⟩

def compile (w u : ℕ) [NeZero u] (xs : List (Opcode p)) : List (Layer p w u) :=
  xs.map lower

def size (ys : List (Layer p w u)) := (ys.map fun l => 1+l.advance.length).sum
def perLayer (p : Profile) (w u : ℕ) := 1 + 2 * Compact.wires p w u

theorem size_exact (xs : List (Opcode p)) :
    size (compile w u xs) = xs.length * perLayer p w u := by
  induction xs with
  | nil => simp [size,compile]
  | cons op xs ih =>
    change 1 + (ops w u op).length + size (compile w u xs) = _
    rw [ops_length,ih,List.length_cons,Nat.succ_mul xs.length, Nat.add_comm]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
