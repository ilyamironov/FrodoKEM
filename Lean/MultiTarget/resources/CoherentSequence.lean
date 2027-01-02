import CoherentMux

/-! Lift a sequence of live-column identities to arbitrary supported
states, retaining the changing invariant throughout the sweep. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}

open private packing linear_extension from UniformBasis
open Routed (On)
variable {I K : Type} [Fintype I] [Fintype K] {wt : I → ℕ} {b : ℕ}
    (e : Layout wt b K)

theorem on_superposition {R S : I → Prop} {U : Unitary I} {V : Unitary K}
    (ok : ∀ x, R x → V (e.pack (EuclideanSpace.single x 1)) =
        e.pack (U (EuclideanSpace.single x 1)) ∧ On S (U (EuclideanSpace.single x 1))) (v : State I) (hv : On R v) :
    V (e.pack v) = e.pack (U v) ∧ On S (U v) := by
  constructor
  · refine linear_extension (w:=fun i => if R i then 0 else 1) (B:=0)
      ((V).toLinearEquiv.toLinearMap.comp (packing e))
      ((packing e).comp U.toLinearEquiv.toLinearMap) ?_ v ?_
    · intro i hi
      change V (e.pack (EuclideanSpace.single i 1)) = _
      exact (ok i (by simpa using hi)).1
    · intro i hi
      by_contra hn
      simp [hv i hn] at hi
  · intro i hi
    by_contra hs
    apply hi
    have ex : v = ∑ x, v x • EuclideanSpace.single x (1:ℂ) := by
      ext x; simp [Pi.single_apply]
    rw [ex,map_sum]
    let atI : State I →ₗ[ℂ] ℂ := ⟨⟨fun v => v i, fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change atI _ = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : v x = 0
    · simp [hx]
    have z : U (EuclideanSpace.single x 1) i = 0 := by
      by_contra a
      exact hs ((ok x (hv x hx)).2 i a)
    rw [map_smul, map_smul, show atI (U (EuclideanSpace.single x 1)) = 0 from z,smul_zero]


theorem passes (g : ℕ → Unitary I) (f : ℕ → Unitary K) (L : ℕ → I → Prop)
    (d : ℕ)
    (ok : ∀ i, i < d → ∀ x, L i x →
      f i (e.pack (EuclideanSpace.single x 1)) = e.pack (g i (EuclideanSpace.single x 1)) ∧
      On (L (i+1)) (g i (EuclideanSpace.single x 1)))
    (v : State I) (hv : On (L 0) v) :
    chain f d (e.pack v) = e.pack (chain g d v) := by
  induction d generalizing f g L v with
  | zero => rfl
  | succ d ih =>
    obtain ⟨a,b⟩ := on_superposition e (U:=g 0) (V:=f 0) (R:=L 0) (S:=L 1)
      (ok 0 (Nat.zero_lt_succ _)) v hv
    rw [chain,chain,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,a]
    exact ih (fun i => g (i+1)) (fun i => f (i+1)) (fun i => L (i+1))
      (fun i hi => ok _ (Nat.succ_lt_succ hi)) _ b

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
