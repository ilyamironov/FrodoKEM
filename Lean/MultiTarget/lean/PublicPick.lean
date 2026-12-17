import JointPick

/-!
A public expansion table can affect every local operation in a strategy.
We evaluate the whole strategy at the *same* table used for key generation,
encryption and re-encryption. The failure bound for this interface does not
assume any independence from the key generation part of that table.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Figure5Expansion
open Frodo.KEM (Profile)
open GHS25.Selector.Seed (IsSelection)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 400000
set_option maxRecDepth 6500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u) (c D Q d : ℕ)
    (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)

/-- The selector uses a single forward experiment with a fair challenge bit. -/
def publicPick : Weight p u :=
  fun T => pick base (A T) c Q T

include fit in
theorem publicPick_valid :
    ∀ T pk g fb, IsSelection (publicPick base A c Q T pk g fb) :=
  fun T => pick_valid base (A T) c Q D d (fit T) T

end
end Frodo.Security.SeedOnly.Wire
