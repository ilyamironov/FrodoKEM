import StreamScript

/-! Certified dynamic loop bounds. A bound is executable: it leaves a
unary register above the existing stack and preserves all older registers. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits}
    {word text : ∀ n, X n → List ℕ → List α} {d : ℕ}


structure Counter (input : ∀ n, X n → Bits) (d : ℕ) (f : ∀ n, X n → List ℕ → ℕ) where
  program : ∀ {α : Type}, Box α Unit
  time : ℕ → ℕ → ℕ
  poly : ∀ {R : ℕ → ℕ}, Poly R → Poly (fun n => time n (R n))
  correct : ∀ {α : Type} n x (ctx : List ℕ) (r : Bits) R, ctx.length = d → (store ctx r).length ≤ R →
    f n x ctx ≤ time n R ∧ (program (α:=α)).OK (Routine.home n (input n x))
      (Box.home [] (store ctx r)) () (Routine.home n (input n x))
      (frame [] (marks (f n x ctx)) (store ctx r)) [] (time n R)

variable {val : ∀ n, X n → List ℕ → ℕ}

def Counter.unary {u : ℕ → ℕ} (g : Unary u) (s : ℕ) :
    Counter input d (fun n _ _ => s*u n) where
  program := findSize g.machine s
  time n R := countCost n (g.time n) (reserve s n (g.time n) (u n) 0 R) + s*u n
  poly hR := (countCost_poly g.polynomial (reserve_poly s g.polynomial (unary_poly g)
      (Poly.const 0) hR)).add ((Poly.const s).mul (unary_poly g))
  correct n x ctx r R _ h := by
    refine ⟨Nat.le_add_left _ _, ?_⟩
    exact (findSize_ok g s n (reserve s n (g.time n) (u n) 0 R) (input n x) (store ctx r)
      (by unfold reserve;omega)).weaken (Nat.le_add_right _ _)

namespace Script

def loopSize (t R : ℕ) := 2*t+2+R

def forCounter (c : Counter input d val) (b : Script input (d+2) word) :
    Script input d (fun n x ctx => iterations (word n x) ctx 0 (val n x ctx)) where
  program := c.program.bind fun _ => (Box.add 1 false).bind fun _ => loop (step b.program) ()
  time n R :=
    let k := c.time n R
    let B := loopSize k R
    k + (100*(B+1) + (k*loopCost B (b.time n B)+cleanup B))
  poly hR := by
    have k := c.poly hR
    have v := (((Poly.const 2).mul k).add (Poly.const 2)).add hR
    have e := v.add (Poly.const 1)
    exact k.add (((Poly.const 100).mul e).add
      ((k.mul (((Poly.const 3000).mul e).add (b.poly v))).add (((Poly.const 1000).mul e).mul e)))
  correct n x ctx r R e h := by
    obtain ⟨hk,g⟩ := c.correct (α:=α) n x ctx r R e h
    let k := val n x ctx
    let B := loopSize (c.time n R) R
    let z := store ctx r
    have a := add_ok (α:=α) (Routine.home n (input n x)) [marks k] z false
    have eq (v : Bits) : Box.home [marks k] v = frame [] (marks k) v := home_snoc [] _ _
    rw [eq,eq] at a
    have t := step_ok b n x ctx r B 0 k e (by simp [B,loopSize,k];omega)
    rw [store_cons,store_cons] at t
    apply first g
    apply chain a t
    have le := Nat.mul_le_mul_right (loopCost B (b.time n B)) hk
    simp only [Box.cost,bank_cons,show bank [] = [] from rfl,List.length_nil,List.length_cons,
      List.length_append,plen,marks_len,z,B,loopSize,k] at le ⊢
    omega

def forSize {u : ℕ → ℕ} (g : Unary u) (b : Script input (d+2) word) :
    Script input d (fun n x ctx => iterations (word n x) ctx 0 (u n)) :=
  (forCounter (Counter.unary g 1) b).congr (by intros;rw [one_mul])

theorem iterations_fixed (l : List α) (ctx : List ℕ) (i k : ℕ) :
    iterations (fun _ => l) ctx i k = copies k l := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iterations,ih]
    unfold copies
    rw [List.replicate_succ,List.flatten_cons]

def cursor (c : Counter input d val) (l : List α) :
    Script input d (fun n x ctx => copies (val n x ctx) l) :=
  (forCounter c (fixed l)).congr (fun _ _ _ _ => iterations_fixed _ _ _ _)

end Script
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
