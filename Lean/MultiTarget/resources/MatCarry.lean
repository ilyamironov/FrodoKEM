import MatLocal

/-! Embed each data register in a slice of the joint workspace with
one fixed cache label. A block controlled by that label preserves the
slice and has the corresponding action there. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open QuantumPuncture QuantumPuncture.Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
open Assembly QuantumChallengeCell
namespace Loader
variable {D I J M K : Type} [Fintype D] [Fintype I] [Fintype K]
    {wt : I → ℕ} {B q : ℕ}

def taggedLayout (d : D) (e : Layout wt B K) : Layout wt B (D × K) :=
  ⟨fun i => (d,e.label i), fun i j hi hj h => e.faithful i j hi hj (congrArg Prod.snd h)⟩

def inject (d : D) (v : State K) : State (D × K) :=
  WithLp.toLp 2 fun x => if x.1 = d then v x.2 else 0

def point {A : Type} (a : A) := EuclideanSpace.single a (1:ℂ)

theorem inject_single (d : D) (k : K) :
    inject d (point k) = point (d,k) := by
  ext ⟨a,b⟩
  by_cases eq : a = d <;> simp [inject,point,eq]

theorem inject_pack (d : D) (e : Layout wt B K) (v : State I) :
    inject d (e.pack v) = (taggedLayout d e).pack v := by
  ext ⟨a,b⟩
  by_cases eq : a = d
  · subst a
    simp [inject,Layout.pack,taggedLayout]
  · simp [inject,Layout.pack,taggedLayout,eq,Ne.symm eq]

theorem act_inject (d : D) (v : State K) (U : D → Unitary K) :
    act U (inject d v) = inject d (U d v) := by
  ext ⟨a,b⟩
  rw [act_apply]
  by_cases eq : a = d
  · subst a
    have same : ((WithLp.equiv 2 _).symm fun j => inject d v (d,j) : State K) = v := by
      ext j
      simp [inject]
    rw [same]
    simp [inject]
  · have off : ((WithLp.equiv 2 _).symm fun j => inject d v (a,j) : State K) = 0 := by
      ext j
      simp [inject,eq]
    rw [off,map_zero]
    simp [inject,eq]

def testSet (E : D → Finset K) : Finset (D × K) :=
  Finset.univ.filter fun y => y.2 ∈ E y.1

theorem carry_gate (d : D) (e : Layout wt B K) (V : Unitary I) (U : D → Unitary K)
    (ok : BasisGate e V (U d)) : BasisGate (taggedLayout d e) V (act U) := by
  intro i hi
  change act U (point (d,e.label i)) = _
  rw [←inject_single, act_inject]
  exact (congrArg (inject d) (ok i hi)).trans (inject_pack ..)

theorem carry_test (d : D) (e : Layout wt B K) (S : Finset I) (U : D → Unitary K)
    (E : D → Finset K) (ok : BasisTest e S (U d) (E d)) :
    BasisTest (taggedLayout d e) S (act U) (testSet E) := by
  rintro i hi ⟨a,b⟩ pos
  change act U (point (d,e.label i)) (a,b) ≠ 0 at pos
  rw [←inject_single,act_inject] at pos
  by_cases ha : a = d
  · subst a
    simpa [testSet] using ok i hi b (by simp [inject] at pos; exact pos)
  · simp [inject,ha] at pos

theorem by_index {A : Type} {C : Type*} {R : A → C → Prop} {xs : List A} {f : Fin q → C}
    (h : List.Forall₂ R xs (List.ofFn f)) {Y : Type*} (g : Fin q → Y)
    (S : A → Y → Prop) (step : ∀ i x, R x (f i) → S x (g i)) :
    List.Forall₂ S xs (List.ofFn g) := by
  have len : xs.length = q := by simpa using h.length_eq
  apply List.forall₂_of_length_eq_of_get (by simp [len])
  intro i hi hj
  have lt : i < q := by rwa [←len]
  have v := h.get hi (by simp [lt])
  simp only [List.get_eq_getElem, List.getElem_ofFn] at v ⊢
  exact step ⟨i,lt⟩ _ v
end Loader
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
