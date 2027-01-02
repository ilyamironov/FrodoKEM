import StructParts
import StructLive
import SparseController

/-! Local column equations suffice. In particular the back end does not
supply a liveness invariant or a proof that database spill is bounded. -/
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

structure Elementary (q d : ℕ) (z : Y) : Prop where
  start : prepared (gate h T (block a.start)) (initial p _) =
    e.pack (blank z ψ n)
  column : ∀ b, Ready q b → ∀ j, j < d → ∀ x, live wt t n B b j x →
    gate h T (block (a.step b j)) (e.pack (EuclideanSpace.single x 1)) =
      e.pack ((tick t n b j).eval z (EuclideanSpace.single x 1))
  read : ∀ i : Option (Fin q), ∀ x, recordWeight wt Y n x ≤ B → ∀ y,
    prepared (gate h T (block (a.read (i.map Fin.val)))) (e.label x) y ≠ 0 →
    (y ∈ probeBit p (a.out (i.map Fin.val)) ↔ test m t n (i.map Fin.val) x)

theorem Elementary.checks {z : Y} (ok : Elementary e h T m t ψ a q d z)
    (valid : SparseDB.Valid wt t) (init : SparseDB.Within wt 0 ψ) :
    Checks e h T m t ψ a q d (live wt t n B) z := by
  refine ⟨ok.start,?_,?_,?_,ok.read⟩
  · intro x hx
    rw [live]
    exact le_trans (le_of_not_gt (fun e => hx (SparseDB.blank_within _ init n x e))) (Nat.zero_le _)
  · intro i x hx
    simp only [live]
    exact ⟨hx,hx⟩
  · intro b hr j hj x hx
    exact ⟨ok.column b hr j hj x hx, tick_live wt _ t B n b j valid x hx⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed
