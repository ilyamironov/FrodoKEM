import FeedCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
open AddressWire.Print (loopFee meter loop_poly)
open private MarkPrint.measure from MarkPrint
open private PublicGen.MonitorPrint.loop_bound from MonitorPrintCost

section
variable {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {v : ∀ j, X j → List ℕ → ℕ} {out : ∀ j, X j → List ℕ → List Bool}
    (c : Counter input 0 v) (body : Script input 2 out)

/-- Charge the counter and all loop control as well as printing the body. -/
def loopClock (j : ℕ) :=
  let k := c.time j 0
  loopFee (c.program (α:=Bool)).states k 0 (meter body j (2*k+2+0))

theorem loopClock_poly : Poly (loopClock c body) := by
  have k := c.poly (Poly.const 0)
  have r := (((Poly.const 2).mul k).add (Poly.const 2)).add (Poly.const 0)
  have m := (Poly.const body.states).add (body.poly r)
  exact loop_poly (Poly.const (c.program (α:=Bool)).states) k (Poly.const 0) m

theorem loopClock_bound (j : ℕ) :
    meter (Script.forCounter c body) j 0 ≤ loopClock c body j :=
  PublicGen.MonitorPrint.loop_bound c (u:=v) (by intros; rfl) body j 0 _
    (Nat.le_refl _)
end

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
local notation "idx" => Counter.reg (input:=In) (d:=2) ⟨1,by omega⟩
local notation "pos₀" => fun j (_ : Packet p (users j) (caps j)) r => slotIndex a j (atReg 1 r)
local notation "one" => script a sz (i:=pos₀) (slotReader a sz idx)
local notation "count₀" => slotCount a sz (d:=0)
local notation "m₀" => printer a sz

def clock := loopClock count₀ one

theorem clock_poly : Poly (clock a sz) := loopClock_poly count₀ one

theorem clock_bound (j : ℕ) : (m₀).machine.states + (m₀).time j ≤ clock a sz j := by
  rw [printer,MarkPrint.measure]
  simp only [allScript,Script.each,AddressWire.Print.meter_congr]
  exact loopClock_bound count₀ one j

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
