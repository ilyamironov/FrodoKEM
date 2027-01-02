import ReserveBody
import OpcodeLiveCorrect
import JoinAssembly

/-! A conditional reduction of the original ExecutesBody goal.

Both arguments to assemble are ordinary Machine.Engine values. Their code
and uniform printers must already use the original placement. Lifting the
lists is a proof device only. The emitted listing is their concatenation.
The four hypotheses below are the outstanding implementation contracts.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Completion
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (sel rest : Engine a sz)
attribute [local irreducible] placeWidth Route.pool

/-- One ordinary binary body printer, at the original work width. -/
def assemble : Engine a sz where
  code i z := sel.code i z ++ rest.code i z
  print := (sel.print.append rest.print).congr (by
    intro i z r _
    rw [AddressWire.Binary.encode_append])

theorem lift_assemble (i : ℕ) (z : Packet p (users i) (caps i)) :
    Route.lift a sz i ((assemble a sz sel rest).code i z) =
      Route.lift a sz i (sel.code i z) ++ Route.lift a sz i (rest.code i z) := by
  simp only [assemble,Route.lift,AddressWire.Install.code,List.map_append]

/-- It suffices to prove exact selection and bounded canonical columns
for the suffix in each execution mode. No normalized slot decomposition
or agreement on unused words is assumed. -/
theorem executesBody
    (selIdeal : ∀ i z h T, Flat.Correct a sz i z h T
      (Assembly.gate h T (AddressWire.run (Route.lift a sz i (sel.code i z)))))
    (restIdeal : ∀ i z h T, OpcodeLive.Cells a sz i z h T
      (Assembly.gate h T (AddressWire.run (Route.lift a sz i (rest.code i z)))))
    (selSeeded : ∀ i z {t} (c : Coins p t) T,
      Flat.Correct a sz i z (PrivateCoins.eval c) T
        ((AddressWire.compile c (Route.lift a sz i (sel.code i z))).run T))
    (restSeeded : ∀ i z {t} (c : Coins p t) T,
      OpcodeLive.Cells a sz i z (PrivateCoins.eval c) T
        ((AddressWire.compile c (Route.lift a sz i (rest.code i z))).run T)) :
    Machine.ExecutesBody a sz (assemble a sz sel rest) := by
  apply (Reserve.executes_iff a sz _).mpr
  constructor
  · intro i z h T
    rw [lift_assemble,AddressWire.run_append]
    have e := restIdeal i z h T
    exact (Join.body_iff a sz i z h T (selIdeal i z h T)
      (e.guard a sz i z h T)).mpr (e.remainder a sz i z h T)
  · intro i z t c T
    rw [lift_assemble,AddressWire.compile_append]
    have e := restSeeded i z c T
    exact (Join.body_iff a sz i z (PrivateCoins.eval c) T (selSeeded i z c T)
      (e.guard a sz i z _ T)).mpr (e.remainder a sz i z _ T)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Completion
