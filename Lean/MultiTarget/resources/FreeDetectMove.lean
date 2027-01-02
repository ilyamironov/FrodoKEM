import FreeDetect
import FreeReindex
import WideFrame

namespace Frodo.Security.SeedOnly.UniformGate.FreeDetect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem move_price (e : I ≃ K) (a : Program p I) (v x y : ℕ) :
    (Free.move e a).weighted v x y = a.weighted v x y := by
  induction a with
  | block a => exact Free.moveShared_cost e a x y
  | lookup => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse _ h => exact h

theorem keep_price (Y : Type) [Fintype Y] (a : Program p (I × J)) (v x y : ℕ) :
    (Free.keep Y a).weighted v x y = a.weighted v x y := by
  rw [Free.keep,move_price,Program.weighted_reserve]

variable (e : K ≃ I × J) (a : Program p (Port p × J))
def transfer : Program p (Port p × K) :=
  Free.move (Equiv.prodCongr (Equiv.refl (Port p)) e.symm) (Free.keep I a)

theorem transfer_price (v x y : ℕ) :
    (transfer e a).weighted v x y = a.weighted v x y := by
  rw [transfer,move_price,keep_price]

theorem transfer_along (h : Tape p) (T : Table p) (V : Unitary J)
    (ok : Along (ext p) V (gate h T a)) :
    Along (ext p) (Wide.Common.transfer e V) (gate h T (transfer e a)) := by
  let f := Equiv.prodCongr (Equiv.refl (Port p)) e.symm
  have t := Free.chain (i:=ext p) (j:=f)
    (Free.keep_ok I a h T (clear p) V ok) (Free.move_ok f (Free.keep I a) h T)
  intro s u agree x
  let v := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e) s
  have hu : ∀ y, u ((f ∘ ext p) y) = v y := fun y => agree (e.symm y)
  have step := t v u hu (e x)
  have eq : (f ∘ ext p) (e x) = ext p x := Prod.ext rfl (e.symm_apply_apply _)
  rw [eq] at step
  exact step

end
end Frodo.Security.SeedOnly.UniformGate.FreeDetect
