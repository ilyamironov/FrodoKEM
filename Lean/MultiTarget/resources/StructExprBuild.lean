import StructExprBank

/-! Compile each node only once, in postorder. The forward result also
holds with an arbitrary output xor, which licenses reverse execution. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructExpr
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {H I : Type} {n : ℕ}


variable {B : Bank I n}
theorem build_ok (H : Type) [Fintype H] (h : Good B) (e : Expr I) (k : ℕ) (x : Word n)
    (fr : Fresh B k x) (fit : root e k < B.cap) :
    ∃ y, Trace B (build B H e k) k (root e k+1) x y ∧
      y (B.pos (root e k)) = e.eval (x ∘ B.src) := by
  induction e generalizing k x with
  | var i =>
    change k < B.cap at fit
    refine ⟨_,write h fit fr (x (B.src i)) _ ?_⟩
    intro b
    have a := copy H (put x B.dst b) (h.clear i k fit.le)
    rw [other _ _ (h.sep i)] at a
    exact a
  | bit v =>
    change k < B.cap at fit
    refine ⟨_,write h fit fr v _ ?_⟩
    intro b
    cases v
    · rw [put_off]; exact fun _ _ => rfl
    · exact flip H _ _
  | lut f a b c ha hb hc =>
    let i := root a k
    let j := root b (i+1)
    let r := root c (j+1)
    have ki : k ≤ i := Nat.le_add_right _ _
    have ij : i < j := Nat.le_add_right _ _
    have jr : j < r := Nat.le_add_right _ _
    have endEq : root (.lut f a b c) k = r+1 := by
      simp only [r,j,i,root,Expr.size]
      omega
    rw [endEq] at fit ⊢
    have ti : i < B.cap := by omega
    have tj : j < B.cap := by omega
    have tr : r < B.cap := by omega
    obtain ⟨x₁,ta,ea⟩ := ha k x fr ti
    obtain ⟨x₂,tb,eb⟩ := hb (i+1) x₁ ta.fresh tj
    obtain ⟨x₃,tc,ec⟩ := hc (j+1) x₂ tb.fresh tr
    obtain ⟨y,tu,eu⟩ := lut_step H h i j r ij jr (lt_add_one _) fit tc.fresh f
    refine ⟨y,(((ta.cat tb (by change k ≤ i+1;omega)).cat tc
      (by change k ≤ j+1;omega)).cat tu (by change k ≤ r+1;omega)),?_⟩
    have ra : x₃ (B.pos i) = a.eval (x ∘ B.src) := by
      rw [tc.low _ (by omega),tb.low _ (by omega)]
      exact ea
    have rb : x₃ (B.pos j) = b.eval (x ∘ B.src) := by
      rw [tc.low _ (by omega),←ta.same]
      exact eb
    have rc : x₃ (B.pos r) = c.eval (x ∘ B.src) := by
      rw [←ta.same,←tb.same]
      exact ec
    rw [eu,ra,rb,rc,Expr.eval]

def finish (B : Bank I n) (H : Type) (e : Expr I) :=
  build B H e 0 ++ [.cx (B.pos (root e 0)) B.dst] ++ undo (build B H e 0)

theorem finish_ok (H : Type) [Fintype H] (h : Good B) (e : Expr I) (x : Word n)
    (fr : Fresh B 0 x) (fit : root e 0 < B.cap) :
    Goes (finish B H e) x (put x B.dst (e.eval (x ∘ B.src))) := by
  obtain ⟨y,r,v⟩ := build_ok H h e 0 x fr fit
  have z := r.forward false
  rw [put_off,put_off] at z
  have mid := copy H y (h.far _ fit.le)
  rw [v] at mid
  exact (z.cat mid).cat (r.forward _).rev

end
end Frodo.Security.SeedOnly.UniformGate.StructExpr
