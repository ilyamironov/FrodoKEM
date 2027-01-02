import LowHeight

/-! A symbolic, depth-first reversible formula compiler. A frame holds three
child values and one truth-table carry. All three children use the same
deeper frames, which are clean again each time a child returns. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {H I A : Type} {n : ℕ}

inductive Gate (A : Type) where
  | x (t : A)
  | cx (i t : A)
  | ccx (i j t : A)

def Gate.lower (H : Type) (f : A → Fin n) : Gate A → Local H n
  | .x t => .x (f t)
  | .cx i t => .cx (f i) (f t)
  | .ccx i j t => .ccx (f i) (f j) (f t)

def pin (dst : A) (tmp : ℕ → A) : QuantumSparseStorage.Reversible.Pin → A
  | .a => tmp 0
  | .b => tmp 1
  | .c => tmp 2
  | .target => dst
  | .scratch => tmp 3

def toGate (m : QuantumSparseStorage.Reversible.Pin → A) : Primitive → Gate A
  | .x t => .x (m t)
  | .cnot i t => .cx (m i) (m t)
  | .toffoli i j t => .ccx (m i) (m j) (m t)

def tape (src : I → A) : Expr I → A → (ℕ → A) → List (Gate A)
  | .var i, dst, _ => [.cx (src i) dst]
  | .bit b, dst, _ => if b then [.x dst] else []
  | .lut f a b c, dst, tmp =>
    let step := fun j => tmp (j+4)
    let kids := tape src a (tmp 0) step ++ tape src b (tmp 1) step ++ tape src c (tmp 2) step
    kids ++ (QuantumSparseStorage.Reversible.compile f).map (toGate (pin dst tmp)) ++ kids.reverse

def slot (e : Expr I) (j : ℕ) : I ⊕ Option (Fin (4 * height e)) :=
  .inr (if h : j < 4 * height e then some ⟨j,h⟩ else none)

def template (e : Expr I) : List (Gate (I ⊕ Option (Fin (4 * height e)))) :=
  tape Sum.inl e (.inr none) (slot e)

def emit (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (4 * height e) → Fin n) : List (Local H n) :=
  (template e).map (Gate.lower H (Sum.elim src (fun j => j.elim dst tmp)))

theorem simple (H : Type) (f : A → Fin n) (g : Gate A) :
    StructExpr.simple (g.lower H f) := by
  intro a
  cases g <;> exact ⟨rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
