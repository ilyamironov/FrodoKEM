import LowInvoiceRows
import LowSelection
import FlatCost

/-! The selector has two user traversals and two sparse-row traversals.
Only the digest and shared expansion operations incur oracle costs. The
ordered history write is counted once at its original wire placement. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open Route (elementary_weighted elementary_charge)
open private Route.Flat.control_atoms Route.Flat.record_atoms Route.Flat.wire_atom from FlatAtoms
open private SelectScan.Price.split from SelectPriceWire
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange markerBound
variable {p : Profile} {n m b d : ℕ}

private theorem ordered (B : SelectWrite.Board n m b d) (p : Profile) (f : BitRecord.Format m b) :
    ∀ g ∈ Route.Flat.program B p f, MarkGate.Elementary g := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  obtain ⟨op,ho,rfl⟩ := List.mem_map.mp hi
  obtain ⟨op',ho',rfl⟩ := List.mem_map.mp ho
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ho'
  have controlled := Route.Flat.control_atoms _ (Route.Flat.control_atoms _
    (Route.Flat.record_atoms p f i))
  exact Route.Flat.wire_atom (B.wires i) _ (controlled z hz)

def gates (p : Profile) (u q w : ℕ) :=
  2*(u*Route.Collect.fetchLength p + (2*(q+q)+2)*rowLength p u + Route.Spread.gates p q) +
    2*q*(9*BitRecord.gateBound (Physical.entryWidth p w))

def runTime (p : Profile) (u q w fee : ℕ) :=
  2*(u*Route.Collect.fetchTime p fee + (2*(q+q)+2)*rowTime p u + Route.Spread.gates p q) +
    2*q*(9*BitRecord.gateBound (Physical.entryWidth p w))

private theorem join_cost {a b c d u v w z : ℕ}
    (ha : a ≤ u) (hb : b ≤ v) (hc : c = w) (hd : d ≤ z) :
    a+b+c+d+(c+b+a) ≤ 2*(u+v+w)+z := by omega

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "M" => 2*(Q+Q)+2
local notation "W" => widths j
local notation "ops" => selection a sz j z
local notation "history" => Route.Flat.orderedCode a sz j

theorem history_elementary : ∀ g ∈ history, MarkGate.Elementary g :=
  ordered (SelectWrite.place a sz j).board p
    (BitRecord.selectionFormat (Classical.arbitrary (Field p)) W)

theorem physical (fee : ℕ) :
    (ops).length ≤ gates p U Q W ∧ AddressWire.charge fee ops ≤ runTime p U Q W fee := by
  obtain ⟨pl,pt⟩ := pass_cost a sz j z fee
  obtain ⟨gl,gt⟩ := gather_cost a sz j z fee
  have sl := First.length a sz j
  have wl : (history).length ≤ 2*Q*(9*BitRecord.gateBound (Physical.entryWidth p W)) :=
    Route.Flat.program_length (SelectWrite.place a sz j).board p
      (BitRecord.selectionFormat (Classical.arbitrary (Field p)) W)
  simp only [selection,prepare,unprepare,List.length_append,AddressWire.charge_append,
    elementary_charge _ (First.elementary a sz j) fee,
    elementary_charge _ (history_elementary a sz j) fee]
  exact ⟨join_cost pl gl sl wl,join_cost pt gt sl wl⟩

theorem selection_weighted (v x : ℕ) :
    (AddressWire.run ops).weighted v x 0 = 4*U*v + 4*M*x := by
  rw [selection,prepare,unprepare,AddressWire.weighted_append,AddressWire.weighted_append,
    AddressWire.weighted_append,AddressWire.weighted_append,AddressWire.weighted_append,
    AddressWire.weighted_append,pass_weight,gather_weight,
    elementary_weighted _ (First.elementary a sz j),
    elementary_weighted _ (history_elementary a sz j)]
  ring

theorem queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run ops).calls = 4*U ∧ (AddressWire.compile coin ops).queries = 4*M := by
  rw [Program.weighted_calls,AddressWire.queries,selection_weighted,selection_weighted]
  simp

/-- The seeded program charges the private operations as local work.
Each list has exactly one terminal identity. -/
theorem seeded_counts {t : ℕ} (coin : Coins p t) :
    (AddressWire.seeded coin ops).calls = 0 ∧
    (AddressWire.compile coin ops).locals + 4*M = (ops).length + 1 := by
  constructor
  · rw [Program.weighted_calls,SelectScan.Price.seeded_eq,selection_weighted]
    simp
  · have eq := SelectScan.Price.split ops 1 0 1
    rw [selection_weighted,selection_weighted] at eq
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero] at eq
    change (AddressWire.seeded coin ops).weighted 0 0 1 + 4*M = _
    rw [SelectScan.Price.seeded_eq]
    omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
