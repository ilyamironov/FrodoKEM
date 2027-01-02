import ReaderObsLet

/-! Supply row addresses on the work tape using certified counters. A row
may also disregard a trailing block of outer registers, which becomes part
of its preserved buffer. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Stack
open Frodo.Security.Simulation UniformCircuit Routine Routine.Streaming
open Routine.Streaming.Box
noncomputable section
set_option maxHeartbeats 300000
variable {α : Type} {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {word : ∀ n, X n → List ℕ → List α} {v : ∀ n, X n → List ℕ → ℕ}

def under (m : Script input d word) (k : ℕ) :
    Script input (d+k) (fun n x r => word n x (r.take d)) where
  program := m.program
  time := m.time
  poly := m.poly
  correct n x ctx r R hd h := by
    have split : store (ctx.take d) (store (ctx.drop d) r) = store ctx r := by
      rw [← store_append,List.take_append_drop]
    rw [← split] at h ⊢
    exact m.correct n x _ _ R (by simp [hd]) h

def bindReg (c : Counter input d v) (m : Script input (d+1) word) :
    Script input d (fun n x r => word n x (v n x r :: r)) where
  program := c.program.bind fun _ => m.program.bind fun _ => erase
  time n R :=
    let t := c.time n R
    let B := 2*t+1+R
    t + (m.time n B + (t+1)*(50*(B+1)))
  poly h := by
    have t := c.poly h
    have B := (((Poly.const 2).mul t).add (Poly.const 1)).add h
    exact t.add ((m.poly B).add ((t.add (Poly.const 1)).mul
      ((Poly.const 50).mul (B.add (Poly.const 1)))))
  correct n x ctx r R hd h := by
    obtain ⟨le,reg⟩ := c.correct (α:=α) n x ctx r R hd h
    let B := 2*c.time n R+1+R
    let k := v n x ctx
    have size : (pack (marks k)).length + (store ctx r).length ≤ B := by
      simp only [B,plen,marks_len,k]
      omega
    have body := m.correct n x (k::ctx) r B (by simp [hd]) (by
      rw [store_cons,List.length_append]
      exact size)
    rw [store_cons] at body
    have pop := erase_ok (α:=α) (Routine.home n (input n x)) (marks k) (store ctx r) B size
    rw [marks_len] at pop
    refine Box.first reg ?_
    rw [← List.append_nil (word n x (v n x ctx :: ctx))]
    exact Box.seq body (pop.weaken (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)))

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Stack
