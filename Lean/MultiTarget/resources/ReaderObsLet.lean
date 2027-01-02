import ReaderObsArithmetic

/-! Store an additional value behind the live registers, use it in
a counter and remove it while preserving the result. Older programs
can leave that trailing register untouched. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}

theorem store_append (ctx tail : List ℕ) (r : Bits) :
    store (ctx ++ tail) r = store ctx (store tail r) := by
  simp [store,regs]

def Read.extend {f : ∀ n, X n → List ℕ → γ} (a : Read input d f) (m : ℕ) :
    Read input (d+m) (fun n x ctx => f n x (ctx.take d)) where
  program := a.program
  time := a.time
  poly := a.poly
  correct n x ctx r R e h := by
    have v : store (ctx.take d) (store (ctx.drop d) r) = store ctx r := by
      rw [← store_append,List.take_append_drop]
    rw [← v] at h ⊢
    exact a.correct n x _ _ R (by simp [e]) h

namespace Counter
variable {f g : ∀ n, X n → List ℕ → ℕ}

def extend (a : Counter input d f) (m : ℕ) :
    Counter input (d+m) (fun n x ctx => f n x (ctx.take d)) where
  program := a.program
  time := a.time
  poly := a.poly
  correct n x ctx r R e h := by
    have v : store (ctx.take d) (store (ctx.drop d) r) = store ctx r := by
      rw [← store_append,List.take_append_drop]
    rw [← v] at h ⊢
    exact a.correct n x _ _ R (by simp [e]) h

def withLast (a : Counter input d f) (b : Counter input (d+1) g) :
    Counter input d (fun n x ctx => g n x (ctx ++ [f n x ctx])) where
  program := a.program.bind fun _ => (slide d).bind fun _ =>
    b.program.bind fun _ => loop (dropStep (d+1)) ()
  time n R :=
    let t := a.time n R
    let K := parked d R t
    let u := b.time n K
    pairCost t u (K+2*u+2)
  poly h := by
    have t := a.poly h
    have K := ((h.add (Poly.const d)).add ((Poly.const 2).mul t)).add (Poly.const 1)
    have u := b.poly K
    exact pairCost_poly t u ((K.add ((Poly.const 2).mul u)).add (Poly.const 2))
  correct := by
    intro α n x ctx r R e h
    let t := a.time n R
    let K := parked d R t
    let u := b.time n K
    let B := K + 2*u + 2
    let k := f n x ctx
    let p := regs ctx
    let v := g n x (ctx ++ [k])
    have ep : p.length = d := by simp [p,regs,e]
    have hr : (bank p).length + r.length ≤ R := by
      simpa only [store,List.length_append,p] using h
    obtain ⟨le,firstOp⟩ := a.correct (α:=α) n x ctx r R e h
    have lek : k ≤ t := le
    have eq : store (ctx ++ [k]) r = store ctx (pack (marks k) ++ r) := by
      rw [store_append,store_cons,store_nil]
    have hz : (store (ctx ++ [k]) r).length ≤ K := by
      rw [eq]
      simp only [store,K,parked,List.length_append,plen,marks_len]
      unfold p at hr
      omega
    obtain ⟨la,secondOp⟩ := b.correct (α:=α) n x (ctx ++ [k]) r K (by simp [e]) hz
    rw [eq] at secondOp
    have lev : v ≤ u := la
    have save := slide_ok (α:=α) (Routine.home n (input n x)) p r k B
      (by unfold B K parked;omega)
    rw [ep] at save
    have drop := dropStep_ok (α:=α) (Routine.home n (input n x)) (marks v::p) r k B
      (by simp only [bank_cons,List.length_append,plen,marks_len,List.length_cons,B,K,parked];omega)
    rw [duo_eq,duo_tail,List.length_cons,ep] at drop
    have ge : k + 1 ≤ B+1 := by unfold B K parked;omega
    refine ⟨?_,?_⟩
    · exact (show v ≤ B by unfold B;omega).trans (Nat.le_add_left _ _)
    · exact (first firstOp (first save (first secondOp
        (drop.weaken (Nat.mul_le_mul_right _ ge))))).weaken (Nat.le_add_right _ _)

end Counter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
