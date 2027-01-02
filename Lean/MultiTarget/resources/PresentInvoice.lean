import PresentClock
import PresentCost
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

/-! Print all presentations in increasing user order. The packet affects
    the listing only via its public keys. The space budget keeps the entire
    listing as well as the running printer and the physical register. -/
open private MarkPrint.checked_of from MarkPrintBound
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "U" => users j
attribute [local irreducible] placeWidth

local notation "m₀" => printer a sz
local notation "xs" => listing a sz j z
local notation "R₀" => clock a sz j

def allBits := U * binaryCap a sz j
def allTime := R₀ + U * (gates p + 1)
def allSpace := MarkPrint.memory j (packetLength p sz j) R₀ +
  allBits a sz j + registerCap a sz j

theorem all_poly :
    Poly (allBits a sz) ∧ Poly (fun j => allTime a sz j) ∧ Poly (fun j => allSpace a sz j) ∧
    Poly (fun n => 2 * allTime a sz n) := by
  obtain ⟨_,reg,gt,bin⟩ := dimensions a sz
  have count := sz.polynomial.1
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

theorem same_keys (z' : Packet p (users j) (caps j)) (e : z.1.keys = z'.1.keys) :
    ((m₀).machine.run j (serial true z) ((m₀).time j)).output =
    ((m₀).machine.run j (serial true z') ((m₀).time j)).output := by
  have equal : code a sz j z = code a sz j z' := by
    funext i
    have eq : delta z i = delta z' i := by
      funext k
      rw [delta,delta,e]
    rw [code,code,eq]
  refine ((m₀).generates j z).2.trans (Eq.trans ?_ ((m₀).generates j z').2.symm)
  rw [listing,listing,equal]

/-- Count a terminal identity separately for each user. -/
theorem budget (fee : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    machine.machine.states + machine.time j + (AddressWire.charge fee xs + U) ≤ allTime a sz j ∧
    raw.length ≤ allBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ allSpace a sz j := by
  obtain ⟨_,price,_⟩ := listing_bound a sz j z fee
  obtain ⟨_,_,_,len,mem⟩ := printed a sz j z
  refine ⟨Nat.add_le_add (clock_bound a sz j) ?_,len,?_⟩
  · rw [Nat.mul_add (U) (gates p) 1,Nat.mul_one]
    exact Nat.add_le_add_right price _
  · intro k hk
    exact Nat.add_le_add (Nat.add_le_add (mem k hk) len) (lane_qubits p (width a sz j) 0)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
