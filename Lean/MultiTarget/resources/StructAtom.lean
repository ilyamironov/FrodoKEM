import StructTape
import UniformBasis

/-! Local basis certificates compose across a clock sweep. Intermediate
support may depend on the instruction index. This lets the workspace hold
temporary database entries, without assuming that every gate preserves the
boundary occupancy bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open private packing linear_extension from UniformBasis
variable {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (e : Layout wt B (Register p (w+1))) (h : Tape p) (T : Table p)

def On (R : I → Prop) (v : State I) := ∀ x, v x ≠ 0 → R x

def Atom (R S : I → Prop) (U : Unitary I) (l : Ops p w) : Prop :=
  ∀ x, R x →
    gate h T (block l) (e.pack (EuclideanSpace.single x 1)) =
      e.pack (U (EuclideanSpace.single x 1)) ∧
    On S (U (EuclideanSpace.single x 1))

theorem Atom.apply {R S : I → Prop} {U : Unitary I} {l : Ops p w}
    (ok : Atom e h T R S U l) (v : State I) (hv : On R v) :
    gate h T (block l) (e.pack v) = e.pack (U v) ∧ On S (U v) := by
  constructor
  · refine linear_extension (w:=fun i => if R i then 0 else 1) (B:=0)
      ((gate h T (block l)).toLinearEquiv.toLinearMap.comp (packing e))
      ((packing e).comp U.toLinearEquiv.toLinearMap) ?_ v ?_
    · intro i hi
      change gate h T (block l) (e.pack (EuclideanSpace.single i 1)) = _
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

theorem sweep_ok (f : ℕ → Ops p w) (g : ℕ → Unitary I) (L : ℕ → I → Prop)
    (d : ℕ) (ok : ∀ i, i < d → Atom e h T (L i) (L (i+1)) (g i) (f i))
    (v : State I) (hv : On (L 0) v) :
    gate h T (block (sweep f d)) (e.pack v) = e.pack (chain g d v) := by
  induction d generalizing f g L v with
  | zero => rfl
  | succ d ih =>
    obtain ⟨a,b⟩ := Atom.apply e h T (ok 0 (Nat.zero_lt_succ _)) v hv
    rw [sweep, Arithmetic.Schedule.block_append, a, chain]
    exact ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i => L (i+1))
      (fun i hi => ok _ (Nat.succ_lt_succ hi)) _ b

theorem single_on {R : I → Prop} (x : I) (hx : R x) :
    On R (EuclideanSpace.single x 1) := by
  intro y hy
  by_cases eq : y = x
  · exact eq.symm ▸ hx
  · simp [eq] at hy

end
end Frodo.Security.SeedOnly.UniformGate.Routed
