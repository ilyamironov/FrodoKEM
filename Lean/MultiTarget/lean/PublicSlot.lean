import Joint
import WireInit
import Selector.ForkOutput

/-! Realizing a single public derivation-query measurement suffices.
The subsequently chosen index is uniform on the padded positions. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

section Generic
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence
variable {D M S R C K Z : Type} {u c : ℕ} [Fintype Z] [Fintype R] [Nonempty R]
    [Fintype M] [Nonempty M] [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

def querySlot (T : Tables u D M S C K) (pk : Fin u → D)
    (salt : GHS5.Slot u c → S) (m : GHS5.Slot u c → M) (dummy : GHS5.Slot u c → K) (b : Bool)
    (enc : D → M → R → C) (z : R) (a : Code u c D M S R C K Z) (ψ : State Z)
    (j : ℕ) (i : Fin u) : ℝ :=
  ∑ x : D × M × S, if publicOwner pk x = some i then GHS25.Selector.Search.address
      ((SeedOnly.lower T pk a []).selectorTrace enc pk z salt (T.hash,m,dummy) b [] ∅ (uniformTable ψ)) j x
    else 0

end Generic

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c : ℕ) (b : Bool)
    (T : Figure5Expansion.Table p) (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p)
local notation "J" => GHS5.Slot u c

/-- A single padded position, with the independent simulator tapes fixed. -/
def trialSlot (k : Derive p → Field p) (f : F p) (v m : J → Field p)
    (s : J → Salt p) (j : ℕ) (i : Fin u) : ℝ :=
  let dig := g ∘ pk
  let enc := fun x => (pke p (primitives p base T)).encrypt (pk (Function.invFun dig x))
  querySlot ⟨k,f,fb⟩ dig s m v b enc (Classical.arbitrary _)
    (emit g (Parallel.compile (A.play pk)) (Hist.empty : History p u c)) (A.initial pk) j i

end
end Frodo.Security.SeedOnly.Wire
