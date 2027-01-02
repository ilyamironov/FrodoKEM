import FeedScanPrint
import FeedScanCost
import FeedInvoice
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


open UniformCircuit.Routine.Streaming
open private MarkPrint.checked_of from MarkPrintBound
open private MarkPrint.measure from MarkPrint

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "In" => packetInput p users caps true
local notation "idx" => Counter.reg (input:=In) (d:=2) ⟨1,by omega⟩
local notation "pos₀" => fun j (_ : Packet p (users j) (caps j)) r => reverseSlot a j (atReg 1 r)
local notation "one" => rowScript a sz (i:=pos₀) (reverseReader a sz idx)
local notation "count₀" => slotCount a sz (d:=0)
local notation "m₀" => scanPrinter a sz
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool


/-- Factor the loop proof before instantiating the row script so that
    checking the bound never expands the full arithmetic printer. -/
private theorem charged_each {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {v : ∀ j, X j → List ℕ → ℕ} {out : ∀ j, X j → List ℕ → List Bool}
    (c : Counter input 0 v) {g : ∀ n, X n → List ℕ → ℕ → List Bool}
    (body : Script input 2 out)
    (e : ∀ n x ctx r j, out n x (r::j::ctx) = g n x ctx j) (j : ℕ) :
    AddressWire.Print.meter (Script.each c body e) j 0 ≤ loopClock c body j :=
  loopClock_bound c body j

def scanClock := loopClock count₀ one

theorem scanClock_poly : Poly (scanClock a sz) := loopClock_poly count₀ one

theorem scanClock_bound (j : ℕ) : (m₀).machine.states + (m₀).time j ≤ scanClock a sz j := by
  rw [scanPrinter,MarkPrint.measure]
  rw [scanScript,AddressWire.Print.meter_congr]
  unfold scanClock
  exact charged_each _ _ _ _

variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "xs" => gather a sz j z
local notation "R₀" => scanClock a sz j

def totalTime := R₀ + (scanTime a j + 1)
def totalSpace := MarkPrint.memory j (packetLength p sz j) R₀ +
  scanBits a sz j + registerCap a sz j

theorem scan_uniform :
    Poly (scanPrinter a sz).time ∧ Poly (scanClock a sz) ∧ Poly (scanBits a sz) ∧
    Poly (fun n => totalTime a sz n) ∧ Poly (fun n => totalSpace a sz n) ∧
    Poly (fun n => 2 * totalTime a sz n) := by
  obtain ⟨_,_,_,_,exec,bits⟩ := scan_poly a sz
  have ctrl := scanClock_poly a sz
  have cost := ctrl.add (exec.add (Poly.const 1))
  have mem := ((memory_poly sz p ctrl).add bits).add (dimensions a sz).2.1
  exact ⟨(m₀).polynomial,ctrl,bits,cost,mem,(Poly.const 2).mul cost⟩

/-- One executable machine prints the interleaved traversal. The
    combined bound counts all oracle primitives and one terminal identity. -/
theorem scan_budget (fee : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + AddressWire.bill fee xs ≤ totalTime a sz j ∧
    raw.length ≤ scanBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ totalSpace a sz j := by
  obtain ⟨_,cost,bits⟩ := gather_cost a sz j z fee
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl
    (scanClock_bound a sz j) bits
  have l := (le_min_iff.mp len).2
  refine ⟨done,((m₀).generates j z).2,parsed,Nat.add_le_add (scanClock_bound a sz j)
    (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add bound l) (lane_qubits p (width a sz j) 0)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
