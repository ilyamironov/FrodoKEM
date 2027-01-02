import MarkPredInput
import DirectEventBits

/-! A candidate owns a digest exactly when it matches and all earlier
entries miss. The requested user can differ from the owner. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_eval any_size both either eqBit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {J : Type} {u : ℕ}

structure Test (J : Type) where
  ask : Expr J
  matchesRow : Expr J
  ciphertext : Expr J

def atUser (i : Fin u) : Expr J → Expr (Fin u × J)
  | .var j => .var (i,j)
  | .bit v => .bit v
  | .lut f a b c => .lut f (atUser i a) (atUser i b) (atUser i c)

theorem eval_atUser (i : Fin u) (e : Expr J) (x : Fin u × J → Bool) :
    (atUser i e).eval x = e.eval (fun j => x (i,j)) := by
  induction e <;> simp [atUser,Expr.eval, *]

theorem size_atUser (i : Fin u) (e : Expr J) : (atUser i e).size = e.size := by
  induction e <;> simp [atUser,Expr.size, *]

def earlier (t : Test J) (j : Fin u) :=
  anyOf (fun k : Fin u => both (.bit (decide (k.val < j.val))) (atUser k t.matchesRow))

def first (t : Test J) (j : Fin u) :=
  both (atUser j t.matchesRow) (both (atUser j t.ciphertext) (eqBit (earlier t j) false))

def expression (t : Test J) (u : ℕ) :=
  both (anyOf (fun i : Fin u => atUser i t.ask)) (anyOf (first (u:=u) t))

def bundle (x : Fin u → J → Bool) : Fin u × J → Bool := fun p => x p.1 p.2

theorem expression_iff (t : Test J) (x : Fin u → J → Bool) :
    (expression t u).eval (bundle x) = true ↔
    (∃ i, t.ask.eval (x i) = true) ∧
      ∃ j, t.matchesRow.eval (x j) = true ∧ t.ciphertext.eval (x j) = true ∧
        ∀ k, k < j → t.matchesRow.eval (x k) ≠ true := by
  have before (j : Fin u) : (earlier t j).eval (bundle x) = false ↔
      ∀ k, k < j → t.matchesRow.eval (x k) ≠ true := by
    rw [← Bool.not_eq_true,earlier,any_eval]
    simp only [both,Expr.eval,Bool.and_eq_true,decide_eq_true_eq,eval_atUser,
      not_exists,not_and,bundle]
    rfl
  simp only [expression,both,Expr.eval,Bool.and_eq_true,any_eval,first,eqBit,
    decide_eq_true_eq,eval_atUser,before]
  rfl

def bound (t : Test J) (u : ℕ) :=
  u*(t.ask.size+1) + u*(t.matchesRow.size+t.ciphertext.size+u*(t.matchesRow.size+2)+3+1)+1

theorem expression_size (t : Test J) (u : ℕ) : (expression t u).size ≤ bound t u := by
  have prior (j : Fin u) : (earlier t j).size ≤ u*(t.matchesRow.size+2) := by
    have hp := any_size (d:=t.matchesRow.size+1)
      (fun k : Fin u => both (.bit (decide (k.val < j.val))) (atUser k t.matchesRow))
      (fun i => by simp only [both,Expr.size,size_atUser]; omega)
    rw [Fintype.card_fin] at hp
    exact hp
  have q := any_size (d:=t.ask.size) (fun i : Fin u => atUser i t.ask)
    (fun i => (size_atUser _ _).le)
  have h := any_size (d:=t.matchesRow.size+t.ciphertext.size+u*(t.matchesRow.size+2)+3)
    (first (u:=u) t) (by
      intro j
      have := prior j
      simp only [first,both,eqBit,Expr.size,size_atUser]
      omega)
  simp only [Fintype.card_fin] at h q
  simp only [expression,both,Expr.size,bound]
  omega

def source [Fintype J] [Rank J] (u : ℕ) (q : Fin u × J) : Fin (u*Fintype.card J) :=
  finProdFinEquiv (q.1,(Rank.enum J).symm q.2)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
