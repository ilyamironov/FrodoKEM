import MatHeaderAlong
import UniformBasis

/-! Transfer all controller checks across an extension with clean
scratch, including the support conditions on both kinds of test. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open QuantumPuncture QuantumPuncture.Rewind Assembly RewindAmplify Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
namespace Extend

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] {wt : I → ℕ} {B : ℕ}
    {a : K → R} (inj : Function.Injective a) (e : Layout wt B K)

def lift (ha : Function.Injective a) (l : Layout wt B K) : Layout wt B R :=
  ⟨a ∘ l.label,fun i j hi hj h => l.faithful i j hi hj (ha h)⟩

theorem lift_at (v : State I) (y : K) :
    (lift inj e).pack v (a y) = e.pack v y := by
  simp [lift,Layout.pack,inj.eq_iff]

theorem lift_off (v : State I) (z : R) (off : ¬ ∃ i, a i = z) :
    (lift inj e).pack v z = 0 := by
  simp only [Layout.pack,lift,Function.comp_apply,WithLp.ofLp_toLp]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => off ⟨e.label i,h⟩

variable {U : Unitary K} {V : Unitary R}
theorem start (ok : Along a U V) (k : K) (v : State I)
    (h : prepared U k = e.pack v) :
    prepared V (a k) = (lift inj e).pack v := by
  have eq : ∀ y, prepared V (a k) (a y) = prepared U k y :=
    ok _ _ (fun y => by simp [inj.eq_iff])
  ext z
  by_cases hz : ∃ i, a i = z
  · obtain ⟨i,rfl⟩ := hz
    rw [eq,h,lift_at]
  · rw [no_escape a inj _ _ eq (by simp [prepared]) z hz,lift_off inj e v z hz]

theorem gate (ok : Along a U V) {W : Unitary I} (h : BasisGate e W U) :
    BasisGate (lift inj e) W V :=
  fun i hi => start inj e ok (e.label i) _ (h i hi)

theorem test (ok : Along a U V) (E : Finset I) (S : Finset K) (F : Finset R)
    (mem : ∀ x, a x ∈ F ↔ x ∈ S) (h : BasisTest e E U S) :
    BasisTest (lift inj e) E V F := by
  intro i hi z pos
  let k := e.label i
  have eq : ∀ y, prepared V (a k) (a y) = prepared U k y :=
    ok _ _ (fun y => by simp [inj.eq_iff])
  change prepared V (a k) z ≠ 0 at pos
  obtain ⟨x,rfl⟩ : ∃ y, a y = z := Classical.byContradiction fun hz => pos (no_escape a inj _ _ eq (by simp [prepared]) z hz)
  rw [eq] at pos
  exact (mem x).trans (h i hi x pos)
end Extend
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
