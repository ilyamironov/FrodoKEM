import Selector.ForkSequence
import Selector.OnePass

/-! The logical monitor can be supplied before the cache is compiled. -/
namespace Frodo.Security.GHSFrodo
open QuantumPuncture.Rewind GHS5 GHS25.Selector
open scoped Classical
noncomputable section

variable {I R V J M H X Z : Type} [Fintype H] [LinearOrder X] [Fintype X]
  [Fintype R] [Nonempty R] [Fintype V] [Fintype Z]

theorem CountedPlan.of_logical {P : Budget.Table I R V → Public.Plan H J M}
    {m : J → M} {qXOF g x y : ℕ}
    {U : Budget.Table I R V → Multiplex.Unitary (Z × Cache.DB X R)}
    (h : Cache.Logical I X R V U x y) (hx : x ≤ qXOF) (hy : y ≤ g)
    (z : Z) (B : Finset (Z × Cache.DB X R))
    (same : ∀ T, Reprogram.iteration (P T) m 0 =
      QROM.acceptMass B (RewindAmplify.prepared (U T) (z,fun _ => none))) :
    CountedPlan P m qXOF g := by
  obtain ⟨C,i,B',hc,eq⟩ := h.readout z B
  exact ⟨_,inferInstance,C,i,B',x,y,hx,hy,hc,fun T => (same T).trans (eq T)⟩

end
end Frodo.Security.GHSFrodo
