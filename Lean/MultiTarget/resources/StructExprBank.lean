import StructExprLut

/-! A postorder allocation uses one fresh bit per syntax node, keeping
a separate final carry bit for all truth tables. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructExpr
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {H I : Type} {n : ℕ}


structure Bank (I : Type) (n : ℕ) where
  src : I → Fin n
  dst : Fin n
  pos : ℕ → Fin n
  cap : ℕ

variable (B : Bank I n)
structure Good : Prop where
  sep : ∀ i, B.src i ≠ B.dst
  clear : ∀ i j, j ≤ B.cap → B.src i ≠ B.pos j
  far : ∀ j, j ≤ B.cap → B.pos j ≠ B.dst
  inj : ∀ i j, i ≤ B.cap → j ≤ B.cap → i ≠ j → B.pos i ≠ B.pos j

def pins (i j k t : ℕ) : Pin → Fin n
  | .a => B.pos i
  | .b => B.pos j
  | .c => B.pos k
  | .target => B.pos t
  | .scratch => B.pos B.cap

def root (e : Expr I) (k : ℕ) := k + 3 * e.size

def build (H : Type) : Expr I → ℕ → List (Local H n)
  | .var i, k => [.cx (B.src i) (B.pos k)]
  | .bit b, k => if b then [.x (B.pos k)] else []
  | .lut f a b c, k =>
    let u := root a k
    let v := root b (u+1)
    let w := root c (v+1)
    build H a k ++ build H b (u+1) ++ build H c (v+1) ++ lut H (pins B u v w (w+1)) f

def Fresh (k : ℕ) (x : Word n) :=
  ∀ i, k ≤ i → i ≤ B.cap → x (B.pos i) = false

variable [Fintype H]
structure Trace (l : List (Local H n)) (k t : ℕ) (x y : Word n) : Prop where
  forward : ∀ b, Goes l (put x B.dst b) (put y B.dst b)
  same : y ∘ B.src = x ∘ B.src
  low : ∀ i, i < k → y (B.pos i) = x (B.pos i)
  fresh : Fresh B t y

variable {B} {x y z : Word n} {k t u : ℕ}
theorem Trace.cat {l r : List (Local H n)} (a : Trace B l k t x y) (b : Trace B r t u y z)
    (le : k ≤ t) : Trace B (l ++ r) k u x z :=
  ⟨fun c => (a.forward c).cat (b.forward c),b.same.trans a.same,
   fun i hi => (b.low i (lt_of_lt_of_le hi le)).trans (a.low i hi),b.fresh⟩

theorem write (h : Good B) (e : k < B.cap) (fr : Fresh B k x) (v : Bool)
    (l : List (Local H n))
    (ok : ∀ b, Goes l (put x B.dst b) (put (put x B.dst b) (B.pos k) v)) :
    Trace B l k (k+1) x (put x (B.pos k) v) ∧ put x (B.pos k) v (B.pos k) = v := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro b; rw [commute _ (h.far k e.le)]; exact ok b
  · exact funext fun i => other x v (h.clear i k e.le)
  · intro i hi; exact other x v (h.inj i k (by omega) e.le hi.ne)
  · intro i hi hi'
    rw [other _ _ (h.inj i k hi' e.le (by omega)),fr i (by omega) hi']
  · rw [put_here,fr k le_rfl e.le,Bool.false_xor]

theorem lut_step (H : Type) [Fintype H] (h : Good B) (i j r : ℕ)
    (ij : i < j) (jr : j < r) (rk : r < k) (e : k < B.cap) (fr : Fresh B k x)
    (f : Bool → Bool → Bool → Bool) :
    ∃ y, Trace B (lut H (pins B i j r k) f) k (k+1) x y ∧
      y (B.pos k) = f (x (B.pos i)) (x (B.pos j)) (x (B.pos r)) := by
  have hm : Function.Injective (pins B i j r k) := by
    intro l m eq
    by_contra ne
    cases l <;> cases m <;> try contradiction
    all_goals simp only [pins] at eq
    all_goals exact h.inj _ _ (by omega) (by omega) (by omega) eq
  refine ⟨_,write h e fr _ _ ?_⟩
  intro b
  have clean : put x B.dst b (B.pos B.cap) = false := by
    rw [other _ _ (h.far _ le_rfl),fr _ e.le le_rfl]
  have step := lut_ok H hm (put x B.dst b) clean f
  simp only [pins,other _ _ (h.far i (by omega)),other _ _ (h.far j (by omega)),
    other _ _ (h.far r (by omega))] at step
  exact step

end
end Frodo.Security.SeedOnly.UniformGate.StructExpr
