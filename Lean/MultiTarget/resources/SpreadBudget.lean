import SpreadClock
import SpreadCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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


open private MarkPrint.checked_of from MarkPrintBound

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "m₀" => printer a sz
attribute [local irreducible] placeWidth pool

variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "xs" => code a sz j
local notation "R₀" => clock a sz j

def totalTime := R₀ + (gates p (a.uniform.time j) + 1)
def totalSpace := MarkPrint.memory j (packetLength p sz j) R₀ +
  binaryCap a sz j + registerCap a sz j

theorem uniform :
    Poly (printer a sz).time ∧ Poly (clock a sz) ∧ Poly (binaryCap a sz) ∧
    Poly (fun n => totalTime a sz n) ∧ Poly (fun n => totalSpace a sz n) ∧
    Poly (fun n => 2 * totalTime a sz n) := by
  obtain ⟨_,reg,exec,bits⟩ := dimensions a sz
  have ctrl := clock_poly a sz
  have cost := ctrl.add (exec.add (Poly.const 1))
  have mem := ((memory_poly sz p ctrl).add bits).add reg
  exact ⟨(m₀).polynomial,ctrl,bits,cost,mem,(Poly.const 2).mul cost⟩

/-- For fixed family index the complete listing is independent of the packet. -/
theorem independent (z' : Packet p (users j) (caps j)) :
    ((m₀).machine.run j (serial true z) ((m₀).time j)).output =
    ((m₀).machine.run j (serial true z') ((m₀).time j)).output :=
  ((m₀).generates j z).2.trans ((m₀).generates j z').2.symm

/-- Keep the printed listing and the common register alongside the running
    machine. Charge one terminal identity for the whole instruction. -/
theorem budget (fee : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + AddressWire.bill fee xs ≤ totalTime a sz j ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ totalSpace a sz j := by
  obtain ⟨_,cost,bits,reg⟩ := physical a sz j fee
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl
    (clock_bound a sz j) bits
  have l := (le_min_iff.mp len).2
  refine ⟨done,((m₀).generates j z).2,parsed,Nat.add_le_add (clock_bound a sz j)
    (Nat.add_le_add_right cost.le 1),l,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add bound l) reg


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
