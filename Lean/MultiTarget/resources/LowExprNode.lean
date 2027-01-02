import LowExprRun

/-! Correctness of the stack frame. Each child proof supplies a clean
reversible XOR, so its workspace can be recycled by its siblings. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {H I : Type} {n : ℕ} [Fintype H]

def Meets (H : Type) [Fintype H] (e : Expr I) := ∀ (src : I → Fin n) (dst : Fin n)
    (tmp : ℕ → Fin n), (∀ i, src i ≠ dst) →
    (∀ i j, j < 4 * height e → src i ≠ tmp j) →
    (∀ j, j < 4 * height e → tmp j ≠ dst) →
    (∀ i j, i < 4 * height e → j < 4 * height e → i ≠ j → tmp i ≠ tmp j) →
    ∀ x : Word n, (∀ j, j < 4 * height e → x (tmp j) = false) →
      StructExpr.Goes (runAt H src e dst tmp) x (put x dst (e.eval (x ∘ src)))

variable {B : StructExpr.Bank I n}
def childCode (H : Type) (B : StructExpr.Bank I n) (k : ℕ) (e : Expr I) :=
  runAt H B.src e (B.pos k) (fun j => B.pos (j+4))

theorem child (h : StructExpr.Good B) (k : ℕ) (hk : k < 3) (e : Expr I)
    (fit : 4 * height e + 3 ≤ B.cap) (ih : Meets (n := n) H e)
    (x : Word n) (fr : StructExpr.Fresh B k x) :
    ∃ y, StructExpr.Trace B (childCode H B k e) k (k+1) x y ∧
      y (B.pos k) = e.eval (x ∘ B.src) := by
  refine ⟨_,StructExpr.write h (by omega) fr _ _ ?_⟩
  intro b
  have v : put x B.dst b ∘ B.src = x ∘ B.src :=
    funext fun i => other _ _ (h.sep i)
  rw [←v]
  refine ih B.src (B.pos k) (fun j => B.pos (j+4)) (fun i => h.clear i k (by omega))
    (fun i j hj => h.clear i _ (by omega))
    (fun j hj => h.inj _ _ (by omega) (by omega) (by omega))
    (fun i j hi hj ne => h.inj _ _ (by omega) (by omega) (by omega))
    (put x B.dst b) ?_
  intro j hj
  rw [other _ _ (h.far _ (by omega))]
  exact fr _ (by omega) (by omega)

theorem pin_inj (h : StructExpr.Good B) (fit : 3 ≤ B.cap) :
    Function.Injective (pin B.dst B.pos) := by
  intro l m eq
  by_contra ne
  cases l <;> cases m <;> try contradiction
  all_goals simp only [pin] at eq
  all_goals first
    | exact h.far _ (by omega) eq
    | exact h.far _ (by omega) eq.symm
    | exact h.inj _ _ (by omega) (by omega) (by omega) eq

theorem node (h : StructExpr.Good B) (f : Bool → Bool → Bool → Bool) (a b c : Expr I)
    (fa : 4 * height a + 3 ≤ B.cap) (fb : 4 * height b + 3 ≤ B.cap)
    (fc : 4 * height c + 3 ≤ B.cap)
    (ha : Meets (n := n) H a) (hb : Meets (n := n) H b) (hc : Meets (n := n) H c)
    (x : Word n) (fr : StructExpr.Fresh B 0 x) :
    StructExpr.Goes (runAt H B.src (.lut f a b c) B.dst B.pos) x
      (put x B.dst ((Expr.lut f a b c).eval (x ∘ B.src))) := by
  obtain ⟨u,ta,ea⟩ := child h 0 (by decide) a fa ha x fr
  obtain ⟨v,tb,eb⟩ := child h 1 (by decide) b fb hb u ta.fresh
  obtain ⟨y,tc,ec⟩ := child h 2 (by decide) c fc hc v tb.fresh
  have r := (ta.cat tb (by decide)).cat tc (by decide)
  have z := r.forward false
  rw [put_off,put_off] at z
  have mid := StructExpr.lut_ok H (pin_inj h (by omega)) y
    (tc.fresh 3 (by decide) (by omega)) f
  have ra : y (B.pos 0) = a.eval (x ∘ B.src) := by
    rw [tc.low _ (by decide),tb.low _ (by decide),ea]
  have rb : y (B.pos 1) = b.eval (x ∘ B.src) := by
    rw [tc.low _ (by decide),eb,ta.same]
  have rc : y (B.pos 2) = c.eval (x ∘ B.src) := by
    rw [ec,tb.same,ta.same]
  simp only [pin,ra,rb,rc] at mid
  exact (z.cat mid).cat (r.forward _).rev

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
