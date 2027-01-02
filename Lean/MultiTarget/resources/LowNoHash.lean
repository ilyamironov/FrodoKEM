import LowHandles
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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

/-- For blocks with no raw private request the logical proof suffices.
This also permits arbitrary controlled local gates and shared requests. -/
theorem compile_without_queryH {p : Profile} {n t : ℕ} (c : Coins p t)
    (xs : List (AddressWire.Instr p n)) (free : .queryH ∉ xs) :
    AddressWire.compile c xs = (AddressWire.run xs).lower (PrivateCoins.eval c) := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    have no : AddressWire.Instr.queryH ≠ g ∧ .queryH ∉ gs := by simpa only [List.mem_cons,not_or] using free
    rw [AddressWire.compile,AddressWire.run,Program.lower,ih no.2]
    cases g <;> first | rfl | exact False.elim (no.1 rfl)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

theorem verified_without_queryH (r : Kind) (e : Engine a sz)
    (ideal : ∀ i packet h T, Implements a sz i packet h T r
      (Assembly.gate h T (AddressWire.run (e.code i packet))))
    (free : ∀ i packet, .queryH ∉ e.code i packet) :
    Verified a sz r e := by
  refine ⟨ideal,?_⟩
  intro i packet t c T
  rw [compile_without_queryH c _ (free i packet)]
  exact ideal i packet _ T

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
