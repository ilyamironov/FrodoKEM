import RouteMarkCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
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

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
local notation "idx" => Counter.reg (input:=In) (d:=2) ⟨1,by omega⟩
local notation "pos₀" => fun j (_ : Packet p (users j) (caps j)) r => slotIndex a j (atReg 1 r)
local notation "one" => script a sz (i:=pos₀) (slotReader a sz idx)
local notation "count₀" => slotCount a sz (d:=0)
local notation "m₀" => printer a sz

/-- The three constituent terms account for address calculation,
literal access, printing the arithmetic gates and uncomputing. -/
def bodyMeter (j R : ℕ) :=
  let i := pos₀
  let r := slotReader a sz idx
  let l := meter (loadPrint a sz (i:=i) r) j R
  let coreCost := meter (corePrint a sz (i:=i) r) j R
  l + coreCost + l

theorem body_eq (j R : ℕ) : meter one j R = bodyMeter a sz j R := by
  simp only [script,AddressWire.Print.meter_congr,AddressWire.Print.meter_append,bodyMeter]

/-- Bound the physical printer, including the control table and the
whole outer loop. The work tape starts with no loop registers. -/
def clock (j : ℕ) :=
  let c := count₀
  let k := c.time j 0
  loopFee (c.program (α:=Bool)).states k 0 (bodyMeter a sz j (2*k+2+0))

theorem clock_poly : Poly (clock a sz) := by
  have k := (count₀).poly (Poly.const 0)
  have r := (((Poly.const 2).mul k).add (Poly.const 2)).add (Poly.const 0)
  have m := (Poly.const (one).states).add ((one).poly r)
  have same : (fun j => bodyMeter a sz j (2*(count₀).time j 0+2+0)) =
      (fun j => meter one j (2*(count₀).time j 0+2+0)) := funext fun _ => (body_eq ..).symm
  exact loop_poly (Poly.const _) k (Poly.const 0) (same.symm ▸ m :
    Poly fun j => bodyMeter a sz j (2*(count₀).time j 0+2+0))

theorem clock_bound (j : ℕ) : (m₀).machine.states + (m₀).time j ≤ clock a sz j := by
  rw [printer,MarkPrint.measure]
  simp only [allScript,Script.each,AddressWire.Print.meter_congr]
  exact PublicGen.MonitorPrint.loop_bound count₀ (u:=fun j _ _ =>
    2*(a.uniform.time j+a.uniform.time j)+2) (by intros; rfl) one j 0 _
    (body_eq a sz j _).le

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
