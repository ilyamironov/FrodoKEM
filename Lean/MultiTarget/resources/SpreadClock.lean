import SpreadPrint
import FeedScanBudget

/-! The printer charges a separate loop for each direction, with a
    descending slot reader in the second loop. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open AddressWire.Print (meter meter_append meter_congr)
open Feed (loopClock loopClock_poly)
open private Feed.charged_each from FeedScanBudget
open private MarkPrint.measure from MarkPrint

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
local notation "idx" => Counter.reg (input:=In) (d:=2) ⟨1,by omega⟩
local notation "asc" => fun j (_ : Packet p (users j) (caps j)) r => slotIndex a j (atReg 1 r)
local notation "desc" => fun j (_ : Packet p (users j) (caps j)) r => Feed.reverseSlot a j (atReg 1 r)
local notation "up₀" => riseScript a sz (i:=asc) (slotReader a sz idx)
local notation "down₀" => fallScript a sz (i:=desc) (Feed.reverseReader a sz idx)
local notation "count₀" => slotCount a sz (d:=0)
local notation "m₀" => printer a sz
attribute [local irreducible] placeWidth pool

def clock (j : ℕ) := loopClock count₀ up₀ j + loopClock count₀ down₀ j

theorem clock_poly : Poly (clock a sz) :=
  (loopClock_poly count₀ up₀).add (loopClock_poly count₀ down₀)

private theorem up_bound (j : ℕ) :
    meter (upScript a sz (d:=0)) j 0 ≤ loopClock count₀ up₀ j := by
  rw [upScript,meter_congr]
  exact Feed.charged_each _ _ _ _

private theorem down_bound (j : ℕ) :
    meter (downScript a sz (d:=0)) j 0 ≤ loopClock count₀ down₀ j := by
  rw [downScript,meter_congr]
  exact Feed.charged_each _ _ _ _

theorem clock_bound (j : ℕ) : (m₀).machine.states + (m₀).time j ≤ clock a sz j := by
  rw [printer,MarkPrint.measure,script,meter_congr,meter_append]
  exact Nat.add_le_add (up_bound a sz j) (down_bound a sz j)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
