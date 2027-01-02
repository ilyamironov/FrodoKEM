import RouteClock
import RouteSingle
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

/-! The closed printer lists all slot markers in increasing order.
Its cost counts one full list and one invocation of each marker.
The surrounding expansion calls are separate scan instructions. -/
open private MarkPrint.checked_of from MarkPrintBound
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "data₀" => laneData a j z i
local notation "sig" => flag a sz j i
local notation "taps" => wire a sz j i
attribute [local irreducible] placeWidth

local notation "m₀" => printer a sz
local notation "xs" => listing a sz j z
local notation "R₀" => clock a sz j

def allBits := M * binaryCap a sz j
def allTime := R₀ + M * (gateCap p U + 1)
def allSpace := MarkPrint.memory j (packetLength p sz j) R₀ +
  allBits a sz j + registerCap a sz j

theorem all_poly :
    Poly (allBits a sz) ∧ Poly (fun j => allTime a sz j) ∧ Poly (fun j => allSpace a sz j) ∧
    Poly (fun n => 2 * allTime a sz n) := by
  obtain ⟨_,reg,gt,bin⟩ := dimensions a sz
  have q := a.uniform.polynomial
  have count := ((Poly.const 2).mul (q.add q)).add (Poly.const 2)
  have t := clock_poly a sz
  have time := t.add (count.mul (gt.add (Poly.const 1)))
  exact ⟨count.mul bin,time,((memory_poly sz p t).add (count.mul bin)).add reg,
    (Poly.const 2).mul time⟩

theorem printed :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    raw.length ≤ allBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space ≤ MarkPrint.memory j (packetLength p sz j) R₀ := by
  have h := (listing_bound a sz j z 0).2.2
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl
    (clock_bound a sz j) h
  refine ⟨done,((m₀).generates j z).2,parsed,(le_min_iff.mp len).2,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact bound

/-- Charge a terminal identity for every marker separately. Keep the
entire listing alongside the printer and full physical register. -/
theorem budget (fee : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    machine.machine.states + machine.time j + (AddressWire.charge fee xs + M) ≤ allTime a sz j ∧
    raw.length ≤ allBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ allSpace a sz j := by
  obtain ⟨n,price,_⟩ := listing_bound a sz j z fee
  obtain ⟨_,_,_,len,mem⟩ := printed a sz j z
  refine ⟨Nat.add_le_add (clock_bound a sz j) ?_,len,?_⟩
  · rw [price,Nat.mul_add (M) (gateCap p U) 1,Nat.mul_one]; exact Nat.add_le_add_right n _
  · intro k hk
    exact Nat.add_le_add (Nat.add_le_add (mem k hk) len) (lane_qubits p (width a sz j) 0)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
