import Selector.Multiplex
import SecurityProofs.GHSFrodo.QueryPlan

/-!
The direct-sum construction and the GHS25 monitor share the query
calculus. A separate success identity identifies a particular
implementation with the reference monitor of the encryption game.
-/
namespace GHS25.Selector.Multiplex
open Frodo.Security
open Frodo.Security.QuantumPuncture.Rewind.Public
open Frodo.Security.RewindAmplify
open scoped Classical
noncomputable section

variable {X V J I H M : Type} [Fintype I] [Fintype H]
  {U : (X → V) → Unitary I} {q : ℕ}

-- Retain the original bridge names for clients of the selector library.
theorem Calls.toFork (h : Calls U q) : GHSFrodo.Reprogram.Calls U q := h
theorem Calls.ofFork (h : GHSFrodo.Reprogram.Calls U q) : Calls U q := h
theorem Reversible.toFork (h : Reversible U q) : GHSFrodo.Reprogram.Reversible U q := h
theorem Reversible.ofFork (h : GHSFrodo.Reprogram.Reversible U q) : Reversible U q := h

theorem fork_mux [Nonempty X] [Fintype J] (F : J → (X → V) → Unitary I) (budget : J → ℕ)
    (h : ∀ j, GHSFrodo.Reprogram.Reversible (F j) (budget j)) (le : ∀ j, budget j ≤ q) :
    GHSFrodo.Reprogram.Reversible (fun T => block (fun j => F j T)) q :=
  Reversible.mux F budget h le

theorem witness [Nonempty X] (P : (X → V) → Plan I J M) (m : J → M)
    (A : (X → V) → Unitary H) (i : H) (B : Finset H) (cost : Reversible A q)
    (same : ∀ T, GHSFrodo.Reprogram.iteration (P T) m 0 = QROM.acceptMass B (prepared (A T) i)) :
    GHSFrodo.Reprogram.Witness P m q :=
  ⟨inferInstance, H, inferInstance, A, i, B, cost, same⟩

end
end GHS25.Selector.Multiplex
