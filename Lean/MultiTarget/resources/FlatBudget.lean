import FlatPrint
import FlatPhysical
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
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

open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (missing plan formulaGates fields indexedEmit)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

open AddressWire.Print (meter meter_append meter_congr)
open Figure5LimitedEncoding (bits)
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "m₀" => printer a sz
local notation "xs" => code a sz j z

open private MarkPrint.checked_of from MarkPrintBound
open private MarkPrint.measure from MarkPrint
local notation "S₀" => writeScript a sz (d:=0)

/-- Charge the three actual scripts, including their finite control. -/
def clock := Spread.prepareClock a sz j + meter S₀ j 0

theorem clock_exact : (m₀).machine.states + (m₀).time j = clock a sz j := by
  rw [printer,MarkPrint.measure,script,meter_congr,meter_append,meter_append,
    clock,Spread.prepareClock,Nat.add_right_comm]

def totalTime (t : ℕ) := clock a sz j + Shadow.setup p t + (runTime a j t + 1)

def totalSpace (t : ℕ) := MarkPrint.memory j (packetLength p sz j) (clock a sz j) +
    binaryCap a sz j + registerCap a sz j + Collect.reserve p t

theorem uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (m₀).time ∧ Poly (clock a sz) ∧ Poly (gates a) ∧
    Poly (binaryCap a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun n => totalTime a sz n (f n)) ∧ Poly (fun n => totalSpace a sz n (f n)) := by
  obtain ⟨_,_,prep,_,_,_,_⟩ := Spread.prepare_uniform a sz hf
  have step : Poly (fun j => meter S₀ j 0) := (Poly.const (S₀).states).add ((S₀).poly (Poly.const 0))
  have clk : Poly (clock a sz) := prep.add step
  obtain ⟨len,time,bin⟩ := dimensions a sz hf
  obtain ⟨_,reg,_,_⟩ := Spread.dimensions a sz
  obtain ⟨room,setup⟩ := Collect.reserve_poly p hf
  exact ⟨(m₀).polynomial,clk,len,bin,reg,(clk.add setup).add (time.add (Poly.const 1)),
    (((memory_poly sz p clk).add bin).add reg).add room⟩

/-- The standalone draw budget is the exact logical call count. -/
theorem standalone :
    Poly (fun n => totalTime a sz n (4*users n)) ∧
    Poly (fun n => totalSpace a sz n (4*users n)) :=
  (uniform a sz ((Poly.const 4).mul sz.polynomial.1)).2.2.2.2.2

/-- Retain the complete listing next to the running printer, common
    register, coefficient storage, fixed basis and reusable Horner workspace. -/
theorem budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz j t := by
  obtain ⟨_,cost,bin,reg⟩ := physical a sz j z t
  have met := (clock_exact a sz j).le
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl met bin
  have l := (le_min_iff.mp len).2
  refine ⟨done,((m₀).generates j z).2,parsed,Nat.add_le_add (Nat.add_le_add_right met _)
      (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound l) reg) (Collect.reserve_le p t)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
