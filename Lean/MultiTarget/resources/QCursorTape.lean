import QAdaptive

/-! # Physical cursor blocks for the generated layers

Number all wires explicitly. A block reads each cursor or response bit
and its complement. The two skip controls are a separate pair of wires.
The token format reserves one additional work wire for its signal.
This file covers the cursor update, with the reply already present. -/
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
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Compact

def pinIndex (p : Profile) (w u : ℕ) : Pin p w u ≃
    (Fin (wires p w u) ⊕ Fin (replyWidth p) ⊕ Bool) where
  toFun
    | .live i => .inl (index p w u i)
    | .answer i => .inr (.inl i)
    | .measured => .inr (.inr true)
    | .zero => .inr (.inr false)
  invFun := Sum.elim (fun i => .live ((index p w u).symm i))
    (Sum.elim .answer (fun b => if b then .measured else .zero))
  left_inv i := by cases i <;> simp
  right_inv i := by rcases i with i|i|(_|_) <;> simp

def span (p : Profile) (w u : ℕ) := (wires p w u + (replyWidth p + 2))*2

def socketIndex (p : Profile) (w u : ℕ) : Socket p w u ≃ Fin (span p w u) :=
  let f := (pinIndex p w u).trans (prepend _ (prepend _ finTwoEquiv.symm))
  (Equiv.prodCongr f finTwoEquiv.symm).trans finProdFinEquiv

def width (p : Profile) (w u : ℕ) := span p w u + (2 + span p w u)

def layout (p : Profile) (w u : ℕ) :
    StepCircuit.Layout (Socket p w u) Bool (Fin 1) (width p w u+1) :=
  let f := socketIndex p w u
  let j := (Equiv.sumCongr f ((Equiv.sumCongr finTwoEquiv.symm f).trans finSumFinEquiv)).trans
    finSumFinEquiv
  (Equiv.sumCongr j (Equiv.refl _)).trans finSumFinEquiv

variable [NeZero u]

def code (l : Layer p w u) : List (Token p) :=
  tokens (layout p w u) l.action

def update (l : Layer p w u) (t : PrivateCoins.Tape p) (T : Table p) :=
  Assembly.gate t T (parse (width p w u) (code l)).boot

def bound (p : Profile) (w u : ℕ) := (3*width p w u+6)*(2*wires p w u+1)

theorem cost (op : Opcode p) (q : ℕ) :
    blockPhysical q (blockOps (layout p w u) op) = 2*wires p w u + 1 := by
  rw [blockOps,(physical_cost _ _ _ _ 0 0 0).1,ops_length]

variable {users work : ℕ → ℕ} (a : Family p users work) (n : ℕ) [NeZero (users n)]
  (pubs : Fin (users n) → Pub p)
local notation "L" => layout p (work n) (users n)

/-- Correctness on every generated step, including steps reached only
after a measurement or a rejection. The register z can be dirty. -/
theorem generated_step (l : Layer p (work n) (users n)) (hl : l ∈ layers a n pubs)
    (t : PrivateCoins.Tape p) (T : Table p) (h : Header p)
    (r : Cursors p (work n) (users n)) (y : Reply p)
    (z : Socket p (work n) (users n) → Bool) (rest : Bits 1) (α : ℂ) :
    let x := inputs (bits r) y
    let s := one ((bits r) .skip)
    let out := eval x s z l.advance
    update l t T (EuclideanSpace.single (StepCircuit.encode L h x s z rest) α) =
      EuclideanSpace.single (StepCircuit.encode L h x s out rest) α ∧
    (∀ i, out (dst i) = (z (dst i) ^^ bits (updateState l.action r y) i)) ∧
    Function.Involutive (update l t T) ∧
    (code l).length ≤ bound p (work n) (users n) := by
  unfold layers compile at hl
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp hl
  intro x s out
  have hc := basis L t T op r y h z rest α
  refine ⟨?_,hc.2.1,?_, token_bound L op⟩
  · rewrite [update,code,parsed]
    exact hc.1
  · rewrite [update,code,parsed]
    intro ψ
    exact physical_twice L t T (ops _ _ op) ψ

theorem stream_bound :
    ((layers a n pubs).flatMap code).length ≤ a.uniform.time n * bound p (work n) (users n) := by
  have h : ∀ xs : List (Opcode p),
      ((compile (work n) (users n) xs).flatMap code).length ≤
        xs.length * bound p (work n) (users n) := by
    intro xs
    induction xs with
    | nil => simp [compile]
    | cons op xs ih =>
      simp only [compile,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,
        Nat.succ_mul xs.length] at *
      rw [Nat.add_comm]
      exact Nat.add_le_add ih (token_bound L op)
  unfold layers
  rw [(a.generated n pubs).2]
  exact (h (a.code n pubs)).trans (Nat.mul_le_mul_right _ (a.uniform.length n pubs))

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
