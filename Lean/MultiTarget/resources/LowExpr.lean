import LowExprNode

/-! Reversible XOR in four workspace bits per level. No assumption is made
on the old target value or on distinctness between source occurrences. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {H I : Type} {n : ℕ}

theorem run_ok (H : Type) [Fintype H] (e : Expr I) : Meets (n := n) H e := by
  induction e with
  | var i =>
    intro src dst tmp d _ _ _ x _
    exact StructExpr.copy H x (d i)
  | bit v =>
    intro src dst tmp _ _ _ _ x _
    cases v
    · rw [Expr.eval,put_off]; exact fun _ _ => rfl
    · exact StructExpr.flip H _ _
  | lut f a b c ha hb hc =>
    intro src dst tmp d away far inj x clean
    simp only [height] at away far inj clean
    let cap := 4 * max (height a) (max (height b) (height c)) + 3
    let B : StructExpr.Bank I n := ⟨src,dst,tmp,cap⟩
    have h : StructExpr.Good B := by
      refine ⟨d,?_,?_,?_⟩
      · intro i j hj; exact away i j (by change j ≤ cap at hj; unfold cap at hj; omega)
      · intro j hj; exact far j (by change j ≤ cap at hj; unfold cap at hj; omega)
      · intro i j hi hj ne
        change i ≤ cap at hi
        change j ≤ cap at hj
        unfold cap at hi hj
        exact inj i j (by omega) (by omega) ne
    have fr : StructExpr.Fresh B 0 x := by
      intro j _ hj
      exact clean j (by change j ≤ cap at hj; unfold cap at hj; omega)
    exact node h f a b c (by dsimp [B,cap]; omega) (by dsimp [B,cap]; omega)
      (by dsimp [B,cap]; omega) ha hb hc x fr

def extend (e : Expr I) (dst : Fin n) (tmp : Fin (4 * height e) → Fin n) (j : ℕ) : Fin n :=
  if h : j < 4 * height e then tmp ⟨j,h⟩ else dst

theorem emit_eq (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (4 * height e) → Fin n) :
    emit H e src dst tmp = runAt H src e dst (extend e dst tmp) := by
  rw [emit,template,reindex]
  congr 1
  funext j
  simp only [Function.comp_apply,slot,extend,Sum.elim_inr]
  split <;> rfl

theorem emit_ok (H : Type) [Fintype H] (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (4 * height e) → Fin n)
    (d : ∀ i, src i ≠ dst) (away : ∀ i j, src i ≠ tmp j) (far : ∀ j, dst ≠ tmp j)
    (inj : Function.Injective tmp) (x : Word n) (clean : ∀ j, x (tmp j) = false) :
    StructExpr.Goes (emit H e src dst tmp) x (put x dst (e.eval (x ∘ src))) := by
  rw [emit_eq]
  refine run_ok H e src dst _ d ?_ ?_ ?_ x ?_
  · intro i j h; rw [extend,dite_eq_left h]; exact away i _
  · intro j h; rw [extend,dite_eq_left h]; exact (far _).symm
  · intro i j hi hj ne
    rw [extend,dite_eq_left hi,extend,dite_eq_left hj]
    exact inj.ne (fun h => ne (congrArg Fin.val h))
  · intro j h; rw [extend,dite_eq_left h]; exact clean _

theorem ok [Fintype H] (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (4 * height e) → Fin n)
    (d : ∀ i, src i ≠ dst) (away : ∀ i j, src i ≠ tmp j) (far : ∀ j, dst ≠ tmp j)
    (inj : Function.Injective tmp) (x : Core H n) (clean : ∀ j, x.2 (tmp j) = false)
    (s : State (Core H n)) :
    chain (emit H e src dst tmp) s (x.1,put x.2 dst (e.eval (x.2 ∘ src))) = s x :=
  emit_ok H e src dst tmp d away far inj x.2 clean x.1 s

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
