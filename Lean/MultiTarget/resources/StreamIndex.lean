import StreamRegister

/-! Accessing an enclosing index or width, with its certified copy cost. -/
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


def atReg (j : ℕ) (ctx : List ℕ) := ctx[j]?.getD 0

theorem split_reg (j : ℕ) (ctx : List ℕ) (h : j < ctx.length) :
    ∃ l r : List ℕ, l.length = j ∧ ctx = l ++ (atReg j ctx)::r := by
  induction ctx generalizing j with
  | nil => simp at h
  | cons a ctx ih =>
    cases j with
    | zero => exact ⟨[],ctx,rfl,rfl⟩
    | succ j =>
      obtain ⟨l,r,e,o⟩ := ih j (Nat.lt_of_succ_lt_succ h)
      exact ⟨a::l,r,congrArg Nat.succ e,congrArg (a::·) o⟩

theorem store_split (l r : List ℕ) (k : ℕ) (z : Bits) :
    store (l ++ k::r) z = bank (regs l) ++ (pack (marks k) ++ store r z) := by
  simp [store,regs]

def Counter.reg (j : Fin d) : Counter input d (fun _ _ => atReg j.val) where
  program := duplicate j.val
  time _ R := duplicateCost (R+j.val)+R
  poly h := by
    have v := (h.add (Poly.const j.val)).add (Poly.const 1)
    exact (((Poly.const 100).mul v).add
      ((Poly.const 2).mul (v.mul ((Poly.const 2000).mul v)))).add h
  correct := by
    intro α n x ctx r R e h
    obtain ⟨l,b,q,o⟩ := split_reg j.val ctx (e.symm ▸ j.isLt)
    have v := congrArg (fun ns => store ns r) o
    simp only [store_split] at v
    rw [v] at h ⊢
    simp only [List.length_append,plen,marks_len] at h
    have el : (regs l).length = j.val := by simp [regs,q]
    refine ⟨by omega, ?_⟩
    have a := duplicate_ok (α:=α) (Routine.home n (input n x)) (regs l) (store b r) (atReg j.val ctx)
      (R+j.val) (by omega)
    rw [el] at a
    exact a.weaken (Nat.le_add_right _ _)

def Counter.const (k : ℕ) : Counter input d (fun _ _ _ => k) where
  program := (Box.add 0 false).bind fun _ => many 0 k
  time _ R := 10*(R+1)+(k*(100*(R+k+1))+1)+k
  poly h := by
    have v := (h.add (Poly.const k)).add (Poly.const 1)
    exact (((Poly.const 10).mul (h.add (Poly.const 1))).add
      (((Poly.const k).mul ((Poly.const 100).mul v)).add (Poly.const 1))).add (Poly.const k)
  correct := by
    intro α n x ctx r R _ h
    refine ⟨Nat.le_add_left _ _, ?_⟩
    have e := many_ok (α:=α) (Routine.home n (input n x)) [] 0 k (R+k) (store ctx r)
      (by simp [bank];omega)
    rw [zero_add] at e
    exact chain (add_ok _ [] (store ctx r) false) e (by simp [Box.cost,bank];omega)

def Script.printReg (j : Fin d) (l : List α) :
    Script input d (fun _ _ ctx => copies (atReg j.val ctx) l) :=
  cursor (Counter.reg j) l

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
