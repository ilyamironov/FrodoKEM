import StructElementary
import StructSelect

/-! The single-column check can dispatch one recorded arm at each fork.
The number of tree nodes examined to select tick j is bounded by j + 1.
No cost for synthesizing the selected operation is implicit here. -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open RewindAmplify
open QuantumPuncture.Rewind.Control (Tree Space blank)
open SparseDB (recordWeight)
variable {I J M H Y : Type} [Fintype I] [Fintype Y] [Nonempty Y]
    {msg : H → J → M} {wt : I → ℕ} {B : ℕ}
    (e : Layout (recordWeight wt Y n) B (Register p (w+1)))
    (h : Tape p) (T : Table p) (m : J → M)
    (t : Tree I J M Y H msg) (ψ : State I) (a : Pieces p w)

theorem on_path (q d : ℕ) (z : Y) :
    Elementary e h T m t ψ a q d z ↔
    (prepared (gate h T (block a.start)) (initial p _) =
      e.pack (blank z ψ n)) ∧
    (∀ b, Ready q b → ∀ j, j < d → ∀ x, live wt t n B b j x →
      visits t n j x ≤ d ∧
      gate h T (block (a.step b j)) (e.pack (EuclideanSpace.single x 1)) =
        e.pack (select z (tick t n b j) x (EuclideanSpace.single x 1))) ∧
    (∀ i : Option (Fin q), ∀ x, recordWeight wt Y n x ≤ B → ∀ y,
      prepared (gate h T (block (a.read (i.map Fin.val)))) (e.label x) y ≠ 0 →
      (y ∈ probeBit p (a.out (i.map Fin.val)) ↔ test m t n (i.map Fin.val) x)) := by
  constructor
  · intro h
    refine ⟨h.start, ?_, h.read⟩
    intro b hb j hj x hx
    exact ⟨(visits_le t j x).trans hj, (h.column _ hb _ hj _ hx).trans
      (congrArg e.pack (select_eq z (tick t n b j) x).symm)⟩
  · rintro ⟨start, run, read⟩
    refine ⟨start, ?_, read⟩
    intro b hb j hj x hx
    exact (run b hb j hj x hx).2.trans
      (congrArg e.pack (select_eq z (tick t n b j) x))
end
end Frodo.Security.SeedOnly.UniformGate.Routed
