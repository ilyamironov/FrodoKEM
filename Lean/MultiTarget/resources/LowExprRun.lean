import LowExprCode

/-! Retargeting and time bound for the depth-first compiler. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {H I A : Type} {n : ℕ}

def runAt (H : Type) (src : I → Fin n) : Expr I → Fin n → (ℕ → Fin n) → List (Local H n)
  | .var i, dst, _ => [.cx (src i) dst]
  | .bit b, dst, _ => if b then [.x dst] else []
  | .lut f a b c, dst, tmp =>
    let step := fun j => tmp (j+4)
    let kids := runAt H src a (tmp 0) step ++ runAt H src b (tmp 1) step ++
      runAt H src c (tmp 2) step
    kids ++ StructExpr.lut H (pin dst tmp) f ++ undo kids

theorem map_rev (H : Type) (f : A → Fin n) (gs : List (Gate A)) :
    gs.reverse.map (Gate.lower H f) = undo (gs.map (Gate.lower H f)) := by
  unfold undo
  rw [←List.map_reverse,List.map_map]
  congr 1
  funext g; cases g <;> rfl

theorem map_table (H : Type) (f : A → Fin n) (dst : A) (tmp : ℕ → A)
    (g : Bool → Bool → Bool → Bool) :
    ((QuantumSparseStorage.Reversible.compile g).map (toGate (pin dst tmp))).map
      (Gate.lower H f) = StructExpr.lut H (pin (f dst) (f ∘ tmp)) g := by
  rw [List.map_map,StructExpr.lut]
  have eq : f ∘ pin dst tmp = pin (f dst) (f ∘ tmp) := by funext p; cases p <;> rfl
  rw [←eq]
  congr 1
  funext i; cases i <;> rfl

theorem reindex (H : Type) (f : A → Fin n) (src : I → A) (e : Expr I)
    (dst : A) (tmp : ℕ → A) :
    (tape src e dst tmp).map (Gate.lower H f) = runAt H (f ∘ src) e (f dst) (f ∘ tmp) := by
  induction e generalizing dst tmp with
  | var => rfl
  | bit b => cases b <;> rfl
  | lut g a b c ha hb hc =>
    simp only [tape,runAt,List.map_append,map_rev,map_table,ha,hb,hc]
    rfl

theorem tape_length (src : I → A) (e : Expr I) (dst : A) (tmp : ℕ → A) :
    (tape src e dst tmp).length ≤ 74 * 7 ^ height e := by
  induction e generalizing dst tmp with
  | var => simp [tape,height]
  | bit v => cases v <;> simp [tape,height]
  | lut f a b c ha hb hc =>
    let step := fun j => tmp (j + 4)
    let m := max (height a) (max (height b) (height c))
    have ta := ha (tmp 0) step
    have tb := hb (tmp 1) step
    have tc := hc (tmp 2) step
    have u := synthesis_size f
    have le (j : ℕ) (h : j ≤ m) := Nat.pow_le_pow_right (by decide : 0 < (7:ℕ)) h
    have la := le (height a) (by unfold m; omega)
    have lb := le (height b) (by unfold m; omega)
    have lc := le (height c) (by unfold m; omega)
    have one : 0 < (7:ℕ) ^ m := by positivity
    simp only [tape,List.length_append,List.length_map,List.length_reverse,height,pow_succ]
    unfold step at ta tb tc
    unfold m at la lb lc one
    omega

theorem length_le (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (4 * height e) → Fin n) :
    (emit H e src dst tmp).length ≤ 74 * 7 ^ height e := by
  rw [emit,List.length_map]
  exact tape_length Sum.inl e (.inr none) (slot e)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
