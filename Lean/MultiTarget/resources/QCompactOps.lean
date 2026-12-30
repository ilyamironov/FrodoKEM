import QCompact
import QControlGate

/-! Lower each next bit to two Toffoli gates. The live, response,
skip-control and destination banks have disjoint wire ranges. -/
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
namespace Compact

abbrev Ops (p : Profile) (w u : ℕ) := List (StepCircuit.Gate (Socket p w u) Bool)
def dst (b : Bit p w u) : Socket p w u := (.live b,false)
variable [NeZero u]

def pairOps (op : Opcode p) (i : Bit p w u) : Ops p w u :=
  [⟨hold i,true,dst i⟩, ⟨source op i,false,dst i⟩]

def ops (w u : ℕ) [NeZero u] (op : Opcode p) :=
  (order p w u).flatMap (pairOps op)

private theorem one_dst (i j : Bit p w u) :
    one (dst i) (dst j) = decide (j=i) := by simp [one,dst]

theorem run_aux (op : Opcode p) (x : Line p w u) (y : Reply p) (z : Socket p w u → Bool)
    (ls : List (Bit p w u)) (h : ls.Nodup) (i : Bit p w u) :
    eval (inputs x y) (one (x .skip)) z (ls.flatMap (pairOps op)) (dst i) =
      (z (dst i) ^^ (decide (i ∈ ls) && mux op x y i)) := by
  induction ls with
  | nil => simp [eval]
  | cons b bs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons,pairOps,List.cons_append,List.nil_append,
      eval,Gate.apply,one_dst,ih hd]
    by_cases eq : i = b
    · subst b
      cases sk : x .skip <;> simp [hn,mux,sk,one]
    · simp [eq]

def next (g : Ops p w u) (x : Line p w u) (y : Reply p) : Line p w u :=
  fun i => eval (inputs x y) (one (x .skip)) (fun _ => false) g (dst i)

theorem next_ok (op : Opcode p) (r : Cursors p w u) (y : Reply p) :
    next (ops w u op) (bits r) y = bits (updateState op r y) := by
  funext i
  rw [next,ops,run_aux _ _ _ _ _ distinct, mux_ok]
  simp [all]

theorem ops_length (op : Opcode p) :
    (ops w u op).length = 2 * wires p w u := by
  have h (bs : List (Bit p w u)) : (bs.flatMap (pairOps op)).length = 2 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih,pairOps,List.flatMap_cons,Nat.mul_succ]
  rw [ops,h,order,List.length_map,List.length_finRange]

variable {E : Type} {n : ℕ} (e : StepCircuit.Layout (Socket p w u) Bool E n)
variable (t : PrivateCoins.Tape p) (T : Table p)

def blockOps (op : Opcode p) := StepCircuit.physical e p (ops w u op)

theorem block_length (op : Opcode p) :
    (blockOps e op).length = 2 * wires p w u := by
  rw [blockOps,physical_length,ops_length]

theorem basis (op : Opcode p) (r : Cursors p w u) (y : Reply p)
    (h : Header p) (z : Socket p w u → Bool) (rest : E → Bool) (a : ℂ) :
    let x := inputs (bits r) y
    let s := one ((bits r) .skip)
    let out := eval x s z (ops w u op)
    Assembly.gate t T (block (blockOps e op)) (EuclideanSpace.single (encode e h x s z rest) a) =
      EuclideanSpace.single (encode e h x s out rest) a ∧
    (∀ i, out (dst i) = (z (dst i) ^^ bits (updateState op r y) i)) ∧
    eval x s out (ops w u op) = z := by
  intro x s out
  refine ⟨physical_basis ..,?_,?_⟩
  · intro i
    unfold out s x ops
    rw [run_aux _ _ _ _ _ distinct, mux_ok]
    simp [all]
  · funext i
    unfold out
    rw [eval_affine x s (eval x s z (ops w u op)),eval_affine x s z]
    simp

variable (layout : StepCircuit.Layout (Socket p w u) Bool E (n+1))

def listing (op : Opcode p) : Assembler.Listing p n := ⟨blockOps layout op,[],[],0⟩

def tokens (op : Opcode p) := Assembler.emit (listing layout op)

theorem parsed (op : Opcode p) :
    (parse n (tokens layout op)).boot = block (blockOps layout op) := by
  rw [tokens,Assembler.parse_emit]
  rfl

theorem uncompute (op : Opcode p) (ψ : State (Register p (n+1))) :
    let U := Assembly.gate t T (parse n (tokens layout op)).boot
    U (U ψ) = ψ := by
  rw [parsed]
  exact physical_twice layout t T (ops w u op) ψ

theorem token_bound (op : Opcode p) :
    (tokens layout op).length ≤ (3*n+6)*(2*wires p w u+1) := by
  simpa [tokens,listing,Assembler.size,block_length] using Assembler.emit_le (listing layout op)

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
