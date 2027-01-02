import ReaderObsArithmetic
import ReaderObsSumLoop

/-! A growing, polynomially bounded sequence of data-dependent terms.
Both loop variables are usable by the body. No bound on the individual
terms beyond their own counter certificates is needed. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
variable {α : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f g : ∀ n, X n → List ℕ → ℕ}

namespace Counter

def sumCost (k L M t : ℕ) := k+(200*(M+1)+(k+1)*(3*sumOverhead M+t))+L

theorem sumCost_poly {k L M t : ℕ → ℕ} (hk : Poly k) (hL : Poly L) (hM : Poly M) (ht : Poly t) :
    Poly fun n => sumCost (k n) (L n) (M n) (t n) := by
  have e := hM.add (Poly.const 1)
  have r := (Poly.const 2000).mul e
  have u := ((Poly.const 3).mul (r.add (e.mul r))).add ht
  exact (hk.add (((Poly.const 200).mul e).add ((hk.add (Poly.const 1)).mul u))).add hL

theorem sumInit (a : Tape) (k : ℕ) (ctx : List ℕ) (r : Bits) (M : ℕ)
    (h : (store (k::0::ctx) r).length + ctx.length + 2 ≤ M) :
    ((Box.add 1 false (α:=α)).bind fun _ => Box.add (ctx.length+2) false).OK a
      (frame [] (marks k) (store ctx r)) ()
      a (Box.home [] (store (k::0::ctx) (pack (marks 0) ++ r))) [] (200*(M+1)) := by
  have q := add_ok (α:=α) a [marks k] (store ctx r) false
  have eq (v : Bits) : Box.home [marks k] v = frame [] (marks k) v := home_snoc [] _ _
  rw [eq,eq] at q
  have init := add_ok (α:=α) a (regs (k::0::ctx)) r false
  have eq' (v : Bits) : Box.home (regs (k::0::ctx)) v =
      Box.home [] (store (k::0::ctx) v) := rfl
  rw [eq',eq',show (regs (k::0::ctx)).length = ctx.length+2 by simp [regs]] at init
  simp only [store_cons] at init ⊢
  refine chain q init ?_
  simp [Box.cost,store,regs,bank] at h ⊢
  omega

def sum (a : Counter input d f) (b : Counter input (d+2) g) :
    Counter input d (fun n x ctx =>
      (List.ofFn (fun j : Fin (f n x ctx) =>
        g n x ((f n x ctx-1-j.val)::j.val::ctx))).sum) where
  program := a.program.bind fun _ =>
    ((Box.add 1 false).bind fun _ => Box.add (d+2) false).bind fun _ =>
      loop (sumStep d b.program) ()
  time n R :=
    let k := a.time n R
    let B := Script.loopSize k R
    let L := k*b.time n B
    let M := sumSize d B L
    sumCost k L M (b.time n M)
  poly h := by
    have k := a.poly h
    have B := (((Poly.const 2).mul k).add (Poly.const 2)).add h
    have L := k.mul (b.poly B)
    have M := (((B.add (Poly.const d)).add (Poly.const 2)).add ((Poly.const 2).mul L)).add (Poly.const 1)
    exact sumCost_poly k L M (b.poly M)
  correct := by
    intro α n x ctx r R e h
    obtain ⟨le,run⟩ := a.correct (α:=α) n x ctx r R e h
    let K := a.time n R
    let k := f n x ctx
    let B := Script.loopSize K R
    let L := K*b.time n B
    let M := sumSize d B L
    have bound : k ≤ K := le
    have len : (store (k::0::ctx) r).length ≤ B := by
      simp only [store_cons,List.length_append,plen,marks_len,B,Script.loopSize]
      omega
    have init := sumInit (α:=α) (Routine.home n (input n x)) k ctx r M
      (by unfold M sumSize;omega)
    rw [e] at init
    have all := sumLoop (α:=α) b n x ctx r B L 0 k 0 e len
      (by rw [zero_add];exact Nat.mul_le_mul_right _ bound)
    simp only [terms,Nat.zero_add] at all
    have costBound := Nat.mul_le_mul_right (3*sumOverhead M + b.time n M) (Nat.succ_le_succ bound)
    exact ⟨all.1.trans (Nat.le_add_left _ _),
      (first run (first init (all.2.weaken costBound))).weaken (Nat.le_add_right _ _)⟩

end Counter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
