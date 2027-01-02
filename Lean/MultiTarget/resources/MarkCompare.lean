import MarkProduct

/-! Evaluate all ciphertext coordinates. There is no early exit on a
mismatch and no input-indexed lookup of a precomputed ciphertext. -/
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
variable {p : Profile}

def every {I A : Type} [Fintype A] [Rank A] (f : A → Expr I) : Expr I :=
  eqBit (anyOf fun i => eqBit (f i) false) false

theorem every_iff {I A : Type} [Fintype A] [Rank A] (f : A → Expr I) (x : I → Bool) :
    (every f).eval x = true ↔ ∀ i, (f i).eval x = true := by
  simp only [every,eqBit,Expr.eval,decide_eq_true_eq,← Bool.not_eq_true,any_eval,
    not_exists,not_not]

def leftMatch (p : Profile) : Expr (Pin p) :=
  every fun z : Fin 8 × Fin p.n => Word.eq (lhs z.1 z.2) (left z.1 z.2)

def rightMatch (p : Profile) : Expr (Pin p) :=
  every fun z : Fin 8 × Fin 8 => Word.eq (rhs z.1 z.2) (right z.1 z.2)

def test (p : Profile) : Test (Pin p) :=
  ⟨asked p,matchesDigest p,both (leftMatch p) (rightMatch p)⟩

variable (r : Input p)
theorem left_iff : (leftMatch p).eval (pins r) = true ↔ r.ct.B' = (result r).B' := by
  have h (i : Fin 8) (j : Fin p.n) : Word.Holds (pins r) (lhs i j) (r.ct.B' i j) :=
    fun _ => rfl
  rw [leftMatch,every_iff]
  simp only [Prod.forall,Word.eq_true (h _ _) (left_holds r _ _)]
  exact ⟨fun h => funext fun i => funext (h i),fun h i j => congrFun (congrFun h i) j⟩

theorem right_iff : (rightMatch p).eval (pins r) = true ↔ r.ct.C = (result r).C := by
  have h (i j : Fin 8) : Word.Holds (pins r) (rhs i j) (r.ct.C i j) := fun _ => rfl
  rw [rightMatch,every_iff]
  simp only [Prod.forall,Word.eq_true (h _ _) (right_holds r _ _)]
  exact ⟨fun h => funext fun i => funext (h i),fun h i j => congrFun (congrFun h i) j⟩

theorem body_iff : (test p).ciphertext.eval (pins r) = true ↔ body r = true := by
  change (both (leftMatch p) (rightMatch p)).eval (pins r) = true ↔ body r = true
  rw [both,Expr.eval,Bool.and_eq_true,left_iff,right_iff,body,decide_eq_true_eq]
  change _ ↔ r.ct = result r
  generalize r.ct = a
  generalize result r = b
  cases a; cases b
  exact (Algebraic.Body.mk.injEq ..).symm.to_iff

theorem test_iff_conditions {u : ℕ} (m : Fin u → Input p) :
    (expression (test p) u).eval (bundle (pins ∘ m)) = true ↔
      (∃ i, chosen (m i) = true) ∧
        ∃ j, same (m j) = true ∧ body (m j) = true ∧ ∀ k, k < j → same (m k) ≠ true := by
  rw [expression_iff]
  have a (r : Input p) : (test p).ask.eval (pins r) = true ↔ chosen r = true := asked_iff r
  have b (r : Input p) : (test p).matchesRow.eval (pins r) = true ↔ same r = true :=
    matchesDigest_iff r
  simp only [Function.comp_apply,a,b,body_iff,Ne]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
