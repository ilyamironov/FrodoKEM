import ReaderObsCore
import ReaderObsArithmeticProduct

/-! Addition, truncated subtraction and strict comparison of arbitrary
unary counters sharing the same caller registers. The extra register is
discarded on every branch. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
variable {α : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f g : ∀ n, X n → List ℕ → ℕ}

namespace Counter
variable (a : Counter input d f) (b : Counter input d g)

/-- Size bound for the original context and the parked second operand. -/
def parked (d R t : ℕ) := R+d+2*t+1

def pairCost (t u B : ℕ) := t+(slideCost B+(u+(B+1)*regCost B))+B

theorem pairCost_poly {t u B : ℕ → ℕ} (ht : Poly t) (hu : Poly u) (hb : Poly B) :
    Poly fun n => pairCost (t n) (u n) (B n) := by
  have e := hb.add (Poly.const 1)
  have c := e.mul ((Poly.const 2000).mul e)
  exact (ht.add ((((Poly.const 100).mul e).add c).add (hu.add c))).add hb

def merge (minus : Bool) : Counter input d (fun n x r => combine minus (f n x r) (g n x r)) where
  program := b.program.bind fun _ => (slide d).bind fun _ =>
    a.program.bind fun _ => loop (drainStep minus d) ()
  time n R :=
    let t := b.time n R
    let K := parked d R t
    let u := a.time n K
    pairCost t u (K+u)
  poly h := by
    have t := b.poly h
    have K := ((h.add (Poly.const d)).add ((Poly.const 2).mul t)).add (Poly.const 1)
    have u := a.poly K
    exact pairCost_poly t u (K.add u)
  correct := by
    intro α n x ctx r R e h
    let t := b.time n R
    let K := parked d R t
    let u := a.time n K
    let B := K + u
    let z := pack (marks (g n x ctx)) ++ r
    let p := regs ctx
    have ep : p.length = d := by simp [p,regs,e]
    have hr : (bank p).length + r.length ≤ R := by
      simpa only [store,List.length_append,p] using h
    obtain ⟨le,firstOp⟩ := b.correct (α:=α) n x ctx r R e h
    have leb : g n x ctx ≤ t := le
    have hz : (store ctx z).length ≤ K := by
      simp only [store,z,K,parked,List.length_append,plen,marks_len]
      unfold p at hr
      omega
    obtain ⟨la,secondOp⟩ := a.correct (α:=α) n x ctx z K e hz
    have lea : f n x ctx ≤ u := la
    have save := slide_ok (α:=α) (Routine.home n (input n x)) p r (g n x ctx) B
      (by unfold B K parked;omega)
    have drain := drain_ok (α:=α) minus (Routine.home n (input n x)) p r
      (f n x ctx) (g n x ctx) B (by unfold B K parked;omega)
    rw [ep] at save drain
    have ge : g n x ctx + 1 ≤ B+1 := by unfold B K parked;omega
    refine ⟨?_,?_⟩
    · refine le_trans ?_ (Nat.le_add_left B _)
      unfold combine B K parked
      split <;> omega
    · exact (first firstOp (first save (first secondOp
        (drain.weaken (Nat.mul_le_mul_right _ ge))))).weaken (Nat.le_add_right _ _)

def add : Counter input d (fun n x r => f n x r + g n x r) := a.merge b false

def sub : Counter input d (fun n x r => f n x r - g n x r) := a.merge b true

theorem multiplyCost_poly {B : ℕ → ℕ} (hb : Poly B) :
    Poly fun n => multiplyCost (B n) := by
  have e := hb.add (Poly.const 1)
  have m := ((Poly.const 10).mul e).add (Poly.const 1)
  have r := (Poly.const 2000).mul m
  have c := m.mul r
  have dup := ((Poly.const 100).mul m).add ((Poly.const 2).mul c)
  exact ((Poly.const 100).mul e).add (e.mul ((r.add dup).add c))

def mul : Counter input d (fun n x r => f n x r * g n x r) where
  program := b.program.bind fun _ => (slide d).bind fun _ =>
    a.program.bind fun _ => product d
  time n R :=
    let t := b.time n R
    let K := parked d R t
    let u := a.time n K
    let B := K+u+u*t
    t+(slideCost B+(u+multiplyCost B))+B
  poly h := by
    have t := b.poly h
    have K := ((h.add (Poly.const d)).add ((Poly.const 2).mul t)).add (Poly.const 1)
    have u := a.poly K
    have B := (K.add u).add (u.mul t)
    have e := B.add (Poly.const 1)
    have slideC := ((Poly.const 100).mul e).add (e.mul ((Poly.const 2000).mul e))
    exact (t.add (slideC.add (u.add (multiplyCost_poly B)))).add B
  correct := by
    intro α n x ctx r R e h
    let t := b.time n R
    let K := parked d R t
    let u := a.time n K
    let B := K+u+u*t
    let z := pack (marks (g n x ctx)) ++ r
    let p := regs ctx
    have ep : p.length = d := by simp [p,regs,e]
    have hr : (bank p).length + r.length ≤ R := by
      simpa only [store,List.length_append,p] using h
    obtain ⟨le,firstOp⟩ := b.correct (α:=α) n x ctx r R e h
    have leb : g n x ctx ≤ t := le
    have hz : (store ctx z).length ≤ K := by
      simp only [store,z,K,parked,List.length_append,plen,marks_len]
      unfold p at hr
      omega
    obtain ⟨la,secondOp⟩ := a.correct (α:=α) n x ctx z K e hz
    have lea : f n x ctx ≤ u := la
    have m := Nat.mul_le_mul lea leb
    have save := slide_ok (α:=α) (Routine.home n (input n x)) p r (g n x ctx) B
      (by unfold B K parked;omega)
    have prod := product_ok (α:=α) (Routine.home n (input n x)) p r
      (f n x ctx) (g n x ctx) B (by unfold B K parked;omega)
    rw [ep] at save prod
    exact ⟨(m.trans (Nat.le_add_left _ (K+u))).trans (Nat.le_add_left _ _),
      (first firstOp (first save (first secondOp prod))).weaken (Nat.le_add_right _ _)⟩

end Counter

def Read.lt (a : Counter input d f) (b : Counter input d g) :
    Read input d (fun n x r => decide (f n x r < g n x r)) :=
  ((Read.truncate 1 (b.sub a)).map (fun i => decide (0 < i.val))).congr (by
    intro n x ctx _
    apply Bool.eq_iff_iff.mpr
    simp [cap,lt_min_iff])

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
