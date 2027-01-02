import PresentMask
import PresentLadder
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! A physical representative for intermediate states. The current address
and flag vary while the rest of the register stays equal to x. -/
variable {p : Profile} {n m : ℕ} (a : Fin m → Fin (n+1)) (f : Fin (n+1))
    (x : AddressWire.Space p (n+1))

def frame (s : Bits m × Bool) : AddressWire.Space p (n+1) :=
  (x.1,x.2.1,fun r => if r = f then s.2 else
    if e : ∃ k, a k = r then s.1 (Classical.choose e) else x.2.2 r)

theorem frame_flag (s : Bits m × Bool) : (frame a f x s).2.2 f = s.2 := by
  simp [frame]

theorem frame_far (s : Bits m × Bool) (r : Fin (n+1)) (rf : r ≠ f) (ra : ∀ k, r ≠ a k) :
    (frame a f x s).2.2 r = x.2.2 r := by
  simp [frame,rf,show ¬∃ k, a k = r from fun ⟨k,e⟩ => ra k e.symm]

theorem frame_bit (ia : Function.Injective a) (off : ∀ k, f ≠ a k) (s : Bits m × Bool)
    (k : Fin m) : (frame a f x s).2.2 (a k) = s.1 k := by
  have e : ∃ l, a l = a k := ⟨k,rfl⟩
  simp only [frame,ite_eq_right (off k).symm,dite_eq_left e,ia (Classical.choose_spec e)]

theorem frame_eq (ia : Function.Injective a) (off : ∀ k, f ≠ a k) (s : Bits m × Bool)
    (y : AddressWire.Space p (n+1)) (bus : y.1 = x.1) (header : y.2.1 = x.2.1)
    (addr : ∀ k, y.2.2 (a k) = s.1 k) (flag : y.2.2 f = s.2)
    (far : ∀ r, (∀ k, r ≠ a k) → y.2.2 r = x.2.2 r) : frame a f x s = y := by
  refine Prod.ext bus.symm (Prod.ext header.symm (funext fun r => ?_))
  by_cases rf : r = f
  · subst r; exact (frame_flag a f x s).trans flag.symm
  by_cases ra : ∃ k, r = a k
  · obtain ⟨k,rfl⟩ := ra
    exact (frame_bit a f x ia off s k).trans (addr k).symm
  exact (frame_far a f x s r rf (not_exists.mp ra)).trans (far r (not_exists.mp ra)).symm


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
