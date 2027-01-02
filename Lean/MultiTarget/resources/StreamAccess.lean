import StreamRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-! An executable finite-valued observation on the live registers, and
case analysis which runs only the selected branch. The input and caller
registers are restored even for a missing source index. -/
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


structure Read (input : ∀ n, X n → Bits) (d : ℕ) (f : ∀ n, X n → List ℕ → γ) where
  program : ∀ {α : Type}, Box α γ
  time : ℕ → ℕ → ℕ
  poly : ∀ {R : ℕ → ℕ}, Poly R → Poly (fun n => time n (R n))
  correct : ∀ {α : Type} n x (ctx : List ℕ) (r : Bits) R, ctx.length = d → (store ctx r).length ≤ R →
    (program (α:=α)).OK (Routine.home n (input n x)) (Box.home [] (store ctx r)) (f n x ctx)
      (Routine.home n (input n x)) (Box.home [] (store ctx r)) [] (time n R)

variable {f : ∀ n, X n → List ℕ → γ} [Fintype γ]

theorem finite_cost (s : Finset γ) (t : γ → ℕ → ℕ) (h : ∀ b, Poly (t b)) :
    Poly (fun n => ∑ b ∈ s, t b n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Poly.const _
  | @insert b s hb ih => simp only [Finset.sum_insert hb]; exact (h b).add ih

/-- Only one continuation runs. Bound the coefficient and degree by their
respective maxima over the branches, including the empty family. -/
theorem finite_max_cost (s : Finset γ) (t : γ → ℕ → ℕ) (h : ∀ b, Poly (t b)) :
    Poly (fun n => s.sup fun b => t b n) := by
  unfold Poly at h
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice h
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice hc
  refine ⟨s.sup c,s.sup k,fun n => Finset.sup_le fun b hb => (hk b n).trans ?_⟩
  exact Nat.mul_le_mul (Finset.le_sup (f:=c) hb)
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (f:=k) hb))

def Read.branch (a : Read input d f)
    {body : γ → ∀ n, X n → List ℕ → List α} (p : ∀ b, Script input d (body b)) :
    Script input d (fun n x ctx => body (f n x ctx) n x ctx) where
  program := a.program.bind fun b => (p b).program
  time n R := a.time n R + Finset.univ.sup (fun b : γ => (p b).time n R)
  poly h := (a.poly h).add (finite_max_cost _ _ (fun b => (p b).poly h))
  correct n x ctx r R e h := by
    apply first (a.correct n x ctx r R e h)
    apply ((p (f n x ctx)).correct n x ctx r R e h).weaken
    exact Finset.le_sup (f:=fun b : γ => (p b).time n R) (Finset.mem_univ _)

def readSize (s n k u t R j m : ℕ) :=
  reserve s n k u t R + 2*(j+m)+1

def readCost (n k t B j : ℕ) := j+(copyCost n k t B+decodeCost B)

theorem readCost_poly {k t B j : ℕ → ℕ} (hk : Poly k) (ht : Poly t) (hB : Poly B) (hj : Poly j) :
    Poly (fun n => readCost n (k n) (t n) (B n) (j n)) := by
  have e := hB.add (Poly.const 1)
  exact hj.add ((copyCost_poly hk ht hB).add (((Poly.const 3000).mul e).mul e))

def Read.ofPrefix {u : ℕ → ℕ} (g : Unary u) (s : ℕ)
    {Y : ℕ → Type} {src : ∀ n, Y n → Bits} {out : ∀ n, Y n → List γ}
    (a : Uniform src out) (proj : ∀ n, X n → Y n)
    (len : ∀ n x, (src n (proj n x)).length = s*u n)
    (pref : ∀ n x, ∃ ys, input n x = src n (proj n x) ++ ys)
    {val : ∀ n, X n → List ℕ → ℕ} (index : Counter input d val) :
    Read input d (fun n x ctx => (out n (proj n x))[val n x ctx]?) where
  program := index.program.bind fun _ =>
    (copyRun g.machine s a.machine Box.select).bind fun _ => decode
  time n R := readCost n (g.time n) (a.time n)
    (readSize s n (g.time n) (u n) (a.time n) R (index.time n R) (Fintype.card γ)) (index.time n R)
  poly hR := by
    have b := reserve_poly s g.polynomial (unary_poly g) a.polynomial hR
    have j := index.poly hR
    exact readCost_poly g.polynomial a.polynomial
      ((b.add ((Poly.const 2).mul (j.add (Poly.const (Fintype.card γ))))).add (Poly.const 1)) j
  correct := by
    intro α n x ctx r R e hR
    obtain ⟨ys,eq⟩ := pref n x
    obtain ⟨hidx,idx⟩ := index.correct (α:=α) n x ctx r R e hR
    rw [eq] at idx ⊢
    let k := val n x ctx
    let B := readSize s n (g.time n) (u n) (a.time n) R (index.time n R) (Fintype.card γ)
    let z := store ctx r
    let aux (xs : List γ) := pack (record k xs) ++ z
    have ez : record k ([] : List γ) = marks k := by simp [record]
    have sz (xs : List γ) : (aux xs).length ≤ 2*(k+Fintype.card γ)+1+z.length := by
      have := record_length k xs
      simp only [aux,List.length_append,plen]
      omega
    have le : n+2*(k+Fintype.card γ)+1+z.length+2*g.time n+2*s*g.time n+s+7+s*u n+2*a.time n ≤ B := by
      unfold B readSize reserve z k
      omega
    have ee := sz []
    have q := copyRun_ok (α:=α) g s a.machine Box.select (fun _ => []) aux
      n (src n (proj n x)) ys (out n (proj n x)) (a.time n) B (len n x) (by omega)
      (by rw [len];omega) (fun xs _ => (sz xs).trans (by omega))
      (fun b xs p _ ep hp => select_ok _ b k B xs p z ep hp (by omega)) (a.generates n (proj n x))
    have flat (l : List γ) : l.flatMap (fun _ => ([] : List α)) = [] := by
      induction l <;> simp [*]
    simp only [aux,flat,ez] at q
    have j := decode_ok (α:=α) (Routine.home n (src n (proj n x) ++ ys)) k B
      (out n (proj n x)).reverse z (by omega)
    rw [List.reverse_reverse] at j
    exact first idx (first q j)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
