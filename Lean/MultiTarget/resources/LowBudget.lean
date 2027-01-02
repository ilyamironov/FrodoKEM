import LowSelectionPrint
import LowInvoice
import MarkBoardSize
import CollectReserve
import RouteSingle
import SpreadCost

/-! Time and space for the original-width selector. The budget includes
printer control, its live tapes, the complete binary listing, the work
register and buses, and the shared private-query setup and scratch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open UniformCircuit.Routine.Streaming
open AddressWire.Binary (lineCap encode_le)
open AddressWire.Print (meter meter_append meter_congr)
open Figure5LimitedEncoding (bits)
open private MarkPrint.checked_of from MarkPrintBound
open private MarkPrint.measure from MarkPrint
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange traversal
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "W" => widths j
local notation "D" => placeWidth a sz j

def gateCap := gates p U Q W
def binaryCap := gateCap a j * lineCap p D
def registerCap := laneQubits p D 0

theorem marker_poly (p : Profile) {u : ℕ → ℕ} (hu : Poly u) :
    Poly fun i => markerBound p (u i) := by
  simp only [marker_explicit]
  exact (((Poly.const (312+3744*pinCount p)).mul (hu.pow 2)).add
    ((Poly.const (780+6*traversal+89076*pinCount p)).mul hu)).add (Poly.const 234)

theorem dimensions {f : ℕ → ℕ} (hf : Poly f) :
    Poly (gateCap a) ∧ Poly (fun i => runTime p (users i) (a.uniform.time i) (widths i) (f i)) ∧
    Poly (binaryCap a sz) ∧ Poly (registerCap a sz) := by
  have u := sz.polynomial.1
  have q := a.uniform.polynomial
  have count := ((Poly.const 2).mul (q.add q)).add (Poly.const 2)
  obtain ⟨_,_,first,_⟩ := Route.Spread.dimensions a sz
  have digest := ((Poly.const 2).mul
    ((Poly.const (Route.Present.gates p)).add (Route.Collect.askCharge_poly p hf))).add
      (Poly.const (Route.Collect.gates p))
  have mark := marker_poly p u
  have sl := count.mul ((Poly.const
    (2*(Route.Feed.gates p + SelectScan.Price.sharedWires p))).add mark)
  have st := count.mul ((Poly.const
    (2*(Route.Feed.gates p + (SelectScan.Price.sharedWires p + 6*(8*p.seedSEBytes))))).add mark)
  have write := Route.Flat.write_poly a
  have len : Poly (gateCap a) := ((Poly.const 2).mul
    (((u.mul (Poly.const (Route.Collect.fetchLength p))).add sl).add first)).add write
  have time := ((Poly.const 2).mul (((u.mul digest).add st).add first)).add write
  have line := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul (placeWidth_poly a sz)).add (Poly.const 3)).mul
      (Poly.const (23+2*portWidth p))))
  exact ⟨len,time,len.mul line,Mark.retained_poly a sz⟩

variable [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "m₀" => printer a sz
local notation "xs" => selection a sz j z
local notation "start₀" => prepareScript a sz (d:=0)
local notation "write₀" => writeScript a sz (d:=0)
local notation "stop₀" => unprepareScript a sz (d:=0)

def clock := meter start₀ j 0 + meter write₀ j 0 + meter stop₀ j 0

theorem clock_exact : (m₀).machine.states + (m₀).time j = clock a sz j := by
  rw [printer,MarkPrint.measure,script,meter_congr,meter_append,meter_append]
  rfl

def totalTime (t : ℕ) :=
  clock a sz j + Shadow.setup p t + (runTime p U Q W t + 1)

def totalSpace (t : ℕ) :=
  MarkPrint.memory j (Route.packetLength p sz j) (clock a sz j) +
    binaryCap a sz j + registerCap a sz j + Route.Collect.reserve p t

attribute [local irreducible] printer clock selection

theorem uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (m₀).time ∧ Poly (fun i => clock a sz i) ∧ Poly (gateCap a) ∧
    Poly (binaryCap a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun i => totalTime a sz i (f i)) ∧ Poly (fun i => totalSpace a sz i (f i)) := by
  have clk : Poly (fun i => clock a sz i) := by
    exact ((Poly.const (m₀).machine.states).add (m₀).polynomial).of_le
      (fun i => (clock_exact a sz i).ge)
  obtain ⟨len,time,bin,reg⟩ := dimensions a sz hf
  obtain ⟨room,setup⟩ := Route.Collect.reserve_poly p hf
  exact ⟨(m₀).polynomial,clk,len,bin,reg,(clk.add setup).add (time.add (Poly.const 1)),
    (((Route.memory_poly sz p clk).add bin).add reg).add room⟩

theorem standalone :
    Poly (fun i => totalTime a sz i (4*users i)) ∧
    Poly (fun i => totalSpace a sz i (4*users i)) :=
  (uniform a sz ((Poly.const 4).mul sz.polynomial.1)).2.2.2.2.2

private theorem account (t : ℕ) (machine : Uniform (packetInput p users caps true)
    (fun i packet => AddressWire.Binary.encode (selection a sz i packet)))
    (met : machine.machine.states + machine.time j ≤ clock a sz j) :
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (D+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz j t := by
  obtain ⟨length,cost⟩ := physical a sz j z t
  have bin : (AddressWire.Binary.encode xs).length ≤ binaryCap a sz j :=
    (encode_le _).trans (Nat.mul_le_mul_right _ length)
  have reg : Storage.bits (AddressWire.Space p (D+1)) ≤ registerCap a sz j := lane_qubits p D 0
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p machine j z _ _ xs rfl met bin
  have l := (le_min_iff.mp len).2
  refine ⟨done,(machine.generates j z).2,parsed,Nat.add_le_add (Nat.add_le_add_right met _)
      (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound : (machine.machine.run j (serial true z) k).space ≤
      MarkPrint.memory j (serial true z).length (clock a sz j) := mem k hk
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound l) reg) (Route.Collect.reserve_le p t)

theorem budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (D+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz j t :=
  account a sz j z t m₀ (clock_exact a sz j).le

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
