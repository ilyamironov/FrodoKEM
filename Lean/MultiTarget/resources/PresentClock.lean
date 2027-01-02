import PresentPrint
import FeedScanBudget

/-! A single counter drives the printer over public users, charging both the
    public-key reads and gate output supplied by the per-user script. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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
open Routed.Joint.Switch.Focus (index0 safe)
open Feed (loopClock loopClock_poly)
open private Feed.charged_each from FeedScanBudget
open private MarkPrint.measure from MarkPrint

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
local notation "idx" => Counter.reg (input:=In) (d:=2) ⟨1,by omega⟩
local notation "pos₀" => fun j (_ : Packet p (users j) (caps j)) r => index0 (users j) (atReg 1 r)
local notation "one" => script a sz (i:=pos₀) (safe idx sz.users)
local notation "count₀" => usersCount a sz (d:=0)
local notation "m₀" => printer a sz

def clock := loopClock count₀ one

theorem clock_poly : Poly (clock a sz) := loopClock_poly count₀ one

theorem clock_bound (j : ℕ) : (m₀).machine.states + (m₀).time j ≤ clock a sz j := by
  rw [printer,MarkPrint.measure]
  rw [allScript,AddressWire.Print.meter_congr]
  unfold clock
  exact Feed.charged_each _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
