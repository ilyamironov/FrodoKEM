import ReaderObsSum
import ReaderObsLet

/-! Clipping the interval of a sum preserves the original countdown in
the body. In particular the cutoff may be zero or past the end. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}

def Read.chooseCounter {t : ∀ n, X n → List ℕ → Bool} (test : Read input d t)
    {f g : ∀ n, X n → List ℕ → ℕ} (a : Counter input d f) (b : Counter input d g) :
    Counter input d (fun n x r => if t n x r then f n x r else g n x r) :=
  test.branchCounter (body:=fun u n x r => if u then f n x r else g n x r) (by
    intro u
    cases u
    · exact b
    · exact a)

def Read.chooseRead {γ : Type} {t : ∀ n, X n → List ℕ → Bool} (test : Read input d t)
    {f g : ∀ n, X n → List ℕ → γ} (a : Read input d f) (b : Read input d g) :
    Read input d (fun n x r => if t n x r then f n x r else g n x r) :=
  test.branchRead (body:=fun u n x r => if u then f n x r else g n x r) (by
    intro u
    cases u
    · exact b
    · exact a)

namespace Counter
variable {f g h : ∀ n, X n → List ℕ → ℕ}

def before (d : ℕ) (body : List ℕ → ℕ) (ctx : List ℕ) : ℕ :=
  if atReg 1 ctx < atReg (d+2) ctx then body (ctx.take (d+2)) else 0

def beforeCounter (b : Counter input (d+2) g) :
    Counter input (d+1+2) (fun n x => before d (g n x)) :=
  ((Read.lt (Counter.reg ⟨1,by omega⟩) (Counter.reg ⟨d+2,by omega⟩)).chooseCounter
    (b.extend 1) (Counter.const 0)).congr (by
      intro n x r _
      simp [before])

theorem take_last (ctx : List ℕ) (cut : ℕ) (e : ctx.length = d) :
    (ctx ++ [cut]).take d = ctx := by
  subst d
  simp

theorem before_terms (g : List ℕ → ℕ) (ctx : List ℕ) (cut i k : ℕ) (e : ctx.length = d) :
    (terms (before d g) (ctx ++ [cut]) i k).sum =
      ((terms g ctx i k).take (cut-i)).sum := by
  induction k generalizing i with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms_succ,terms_succ,List.sum_cons,ih]
    have v : atReg (d+2) (k::i::(ctx ++ [cut])) = cut := by
      subst d
      simp [atReg]
    have e' : (k::i::(ctx ++ [cut])).take (d+2) = k::i::ctx := by
      rw [List.take_succ_cons,List.take_succ_cons,take_last ctx cut e]
    rw [before,v,e',show atReg 1 (k::i::(ctx ++ [cut])) = i from rfl]
    by_cases h : i < cut
    · rw [ite_eq_left h,show cut-i = cut-(i+1)+1 by omega,List.take_succ_cons,List.sum_cons]
    · rw [ite_eq_right h,show cut-i = 0 by omega,show cut-(i+1) = 0 by omega]
      simp

def prefixSum (a : Counter input d f) (b : Counter input (d+2) g) (cut : Counter input d h) :
    Counter input d (fun n x ctx =>
      ((List.ofFn (fun j : Fin (f n x ctx) =>
        g n x ((f n x ctx-1-j.val)::j.val::ctx))).take (h n x ctx)).sum) :=
  (cut.withLast ((a.extend 1).sum (beforeCounter b))).congr (by
    intro n x ctx e
    rw [take_last ctx _ e]
    simpa only [terms,Nat.zero_add,Nat.sub_zero] using
      before_terms (g n x) ctx (h n x ctx) 0 (f n x ctx) e)

end Counter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
