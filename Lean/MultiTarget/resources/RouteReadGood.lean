import RouteExactCore
import StructControlBase
import Branch

/-! Only public probe preparations and reference actions execute on
the monitor tape. The hidden alternatives are used by the comparison. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c : ℕ}

def Good (p : Profile) {I J M Y H : Type} [Fintype I] {msg : H → J → M} :
    Branch.Tree I J M Y H msg → Prop
  | .done _ => True
  | .gate U t => Exact p U ∧ Good p t
  | .split _ t => ∀ y, Good p (t y)
  | .probe q _ _ t => Exact p q.prepare ∧ Exact p q.reference ∧ Good p t
  | .ask _ _ _ _ t => ∀ m, Good p (t m)

open Source Physical.HeaderGate
theorem Exact.localGate (T : Table p) (g : Local (Source.Frame p) (w+1)) :
    Exact p (Source.localGate g) := by
  let n := Translate.spill p + 3
  let j : Scratch (Translate.spill p) n := Function.Embedding.refl _
  let r : Bits n := fun _ => false
  let h : Tape p := fun _ => Vector.replicate _ 0
  exact ⟨_,⟨route r,route_injective p w r⟩,Structural.Control.base j g,
    Structural.Control.base_ok h T j r (fun _ => rfl) g⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
