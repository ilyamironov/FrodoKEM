import MonitorMatch

/-! Basis-vector obligations suffice for every live superposition.
In a predicate circuit only the support of each encoded column matters. -/
namespace Frodo.Security.SeedOnly.UniformGate
open QuantumPuncture QuantumPuncture.Rewind SparseDB RewindAmplify Assembly
open Frodo Figure5Expansion PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
variable {p : Profile} {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
variable {J M : Type} {e : Layout w B K} {h : Tape p} {T : Table p} {m : J → M}

def BasisGate (e : Layout w B K) (U : Unitary I) (V : Unitary K) : Prop :=
  ∀ i, w i ≤ B →
    V (EuclideanSpace.single (e.label i) 1) = e.pack (U (EuclideanSpace.single i 1))

def BasisTest (e : Layout w B K) (E : Finset I) (U : Unitary K) (T : Finset K) : Prop :=
  ∀ i, w i ≤ B → ∀ k, U (EuclideanSpace.single (e.label i) 1) k ≠ 0 → (k ∈ T ↔ i ∈ E)

def BasisMatches (e : Layout w B K) (h : Tape p) (T : Table p) (m : J → M)
    (x : Probe I J M) (y : Cell p K) : Prop :=
  BasisGate e x.prepare (gate h T y.before) ∧
  BasisGate e x.reference (gate h T y.oracle) ∧
  BasisTest e (x.layer m).marked (gate h T y.test) y.ready

structure BasisParts (e : Layout w B K) (h : Tape p) (T : Table p) (m : J → M)
    (P : Public.Plan I J M) (s : Script p K) : Prop where
  start : prepared (gate h T s.boot) s.initial = e.pack P.input
  probes : List.Forall₂ (BasisMatches e h T m) P.probes s.cells
  decision : BasisTest e P.event (gate h T s.decide) s.event

private def packing (e : Layout w B K) : State I →ₗ[ℂ] State K where
  toFun := e.pack
  map_add' := by
    intro v u
    ext k
    change (∑ i, if e.label i = k then v i + u i else 0) =
      (∑ i, if e.label i = k then v i else 0) + ∑ i, if e.label i = k then u i else 0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  map_smul' := by
    intro c v
    ext k
    change (∑ i, if e.label i = k then c * v i else 0) =
      c * ∑ i, if e.label i = k then v i else 0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp

private def miss (E : Finset I) : State I →ₗ[ℂ] State I where
  toFun := keep E
  map_add' := by intro u v; ext i; by_cases h : i ∈ E <;> simp [keep,h]
  map_smul' := by intro c v; ext i; by_cases h : i ∈ E <;> simp [keep,h]

private theorem linear_extension (A D : State I →ₗ[ℂ] State K)
    (cols : ∀ i, w i ≤ B → A (EuclideanSpace.single i 1) = D (EuclideanSpace.single i 1))
    (v : State I) (hv : Within w B v) : A v = D v := by
  have expand : v = ∑ i, v i • EuclideanSpace.single i (1:ℂ) := by
    ext i
    simp [Pi.single_apply]
  rw [expand,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  by_cases h : w i ≤ B
  · rw [cols i h]
  · rw [hv i (lt_of_not_ge h),zero_smul,zero_smul]

theorem BasisGate.correct {U : Unitary I} {V : Unitary K} (g : BasisGate e U V) :
    ImplementsGate e U V := by
  refine linear_extension (V.toLinearEquiv.toLinearMap.comp (packing e))
    ((packing e).comp U.toLinearEquiv.toLinearMap) ?_
  intro i hi
  change V (e.pack (EuclideanSpace.single i 1)) = _
  rw [e.single]
  exact g i hi

theorem BasisTest.correct {E : Finset I} {U : Unitary K} {S : Finset K}
    (g : BasisTest e E U S) : Detects e E U S := by
  let V := U.toLinearEquiv.toLinearMap.comp (packing e)
  refine linear_extension ((miss S).comp V) (V.comp (miss E)) ?_
  intro i hi
  change keep S (U (e.pack (EuclideanSpace.single i 1))) =
    U (e.pack (keep E (EuclideanSpace.single i 1)))
  rw [e.single]
  have m : keep E (EuclideanSpace.single i (1:ℂ)) =
      if i ∈ E then 0 else EuclideanSpace.single i 1 := by
    ext j
    by_cases eq : i = j
    · subst j; split <;> simp_all [keep]
    · split <;> simp [keep,Ne.symm eq]
  rw [m]
  have empty : e.pack 0 = 0 := (packing e).map_zero
  ext k
  by_cases z : U (EuclideanSpace.single (e.label i) 1) k = 0
  · split <;> simp [keep,z,empty,e.single]
  · by_cases yes : i ∈ E <;> simp [keep,g i hi k z,yes,empty,e.single]

theorem BasisParts.correct {P : Public.Plan I J M} {s : Script p K}
    (g : BasisParts e h T m P s) : Compatible e h T m P s :=
  ⟨g.start,g.probes.imp fun _ _ a => ⟨a.1.correct,a.2.1.correct,a.2.2.correct⟩,g.decision.correct⟩

end
end Frodo.Security.SeedOnly.UniformGate
