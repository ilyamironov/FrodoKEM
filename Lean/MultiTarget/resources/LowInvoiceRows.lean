import LowMarkCost
import LowQuery
import LowRow
import LowPass
import CollectFetchCost

/-! Original-width accounting for the public-key and sparse-row loops. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open SelectScan.Price (privateWires sharedWires private_price shared_price)
open Route (elementary_weighted elementary_charge)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange markerBound
variable {p : Profile} {n : ℕ}

private theorem list_cost {I : Type} (is : List I) (f : I → List (AddressWire.Instr p n))
    {fee l c : ℕ} (ok : ∀ i, (f i).length ≤ l ∧ AddressWire.charge fee (f i) ≤ c) :
    (is.flatMap f).length ≤ is.length*l ∧ AddressWire.charge fee (is.flatMap f) ≤ is.length*c := by
  refine ⟨Route.flat_bound is f (fun i => (ok i).1),?_⟩
  induction is with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl 0
  | cons i is ih =>
    rw [List.flatMap_cons,AddressWire.charge_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (ok i).2

private theorem list_weight {I : Type} (is : List I) (f : I → List (AddressWire.Instr p n))
    {v x k : ℕ} (ok : ∀ i, (AddressWire.run (f i)).weighted v x 0 = k) :
    (AddressWire.run (is.flatMap f)).weighted v x 0 = is.length*k := by
  induction is with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons i is ih =>
    rw [List.flatMap_cons,AddressWire.weighted_append,ok,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def rowLength (p : Profile) (u : ℕ) :=
  2*(Route.Feed.gates p + sharedWires p) + markerBound p u

def rowTime (p : Profile) (u : ℕ) :=
  2*(Route.Feed.gates p + (sharedWires p + 6*(8*p.seedSEBytes))) + markerBound p u

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "M" => 2*(Q+Q)+2

theorem pass_cost (fee : ℕ) :
    (CopyKey.pass a sz j z).length ≤ U*Route.Collect.fetchLength p ∧
    AddressWire.charge fee (CopyKey.pass a sz j z) ≤ U*Route.Collect.fetchTime p fee := by
  rw [CopyKey.pass]
  have bound (i : Fin U) :
      (CopyKey.fetch a sz j z i).length ≤ Route.Collect.fetchLength p ∧
      AddressWire.charge fee (CopyKey.fetch a sz j z i) ≤ Route.Collect.fetchTime p fee := by
    obtain ⟨c,l⟩ := direct_exact a sz j z fee
    have s : (ShowKey.code a sz j z i).length ≤ Route.Present.gates p := ShowKey.bound a sz j z i
    have k : (CopyKey.code a sz j i).length = Route.Collect.gates p := CopyKey.length a sz j i
    simp only [CopyKey.fetch,ShowKey.enter,ShowKey.leave,AddressWire.charge_append,
      List.length_append,c,l,elementary_charge _ (ShowKey.elementary a sz j z i) fee,
      elementary_charge _ (CopyKey.elementary a sz j i) fee,k,Route.Collect.fetchLength,
      Route.Collect.fetchTime,Route.Collect.askLength]
    constructor <;> omega
  simpa only [List.length_finRange] using list_cost (List.finRange U) _ bound

theorem gather_cost (fee : ℕ) :
    (Scan.gather a sz j z).length ≤ M * rowLength p U ∧
    AddressWire.charge fee (Scan.gather a sz j z) ≤ M * rowTime p U := by
  rw [Scan.gather,Scan.rows]
  have bound (i : Fin M) :
      (Scan.row a sz j z i).length ≤ rowLength p U ∧
      AddressWire.charge fee (Scan.row a sz j z i) ≤ rowTime p U := by
    obtain ⟨c,l⟩ := ask_exact a sz j z fee
    have m := marker_length a sz j z i
    simp only [Scan.row,AddressWire.charge_append,List.length_append,c,l,
      elementary_charge _ (Seed.elementary a sz j i) fee,Seed.length,
      elementary_charge _ (code_elementary a sz j z i) fee,rowLength,rowTime]
    constructor <;> omega
  simpa only [List.length_reverse,List.length_finRange] using
    list_cost (List.finRange M).reverse _ bound

theorem pass_weight (v x : ℕ) : (AddressWire.run (CopyKey.pass a sz j z)).weighted v x 0 = U*(2*v) := by
  have one (i : Fin U) : (AddressWire.run (CopyKey.fetch a sz j z i)).weighted v x 0 = 2*v := by
    rw [CopyKey.fetch,ShowKey.enter,ShowKey.leave,AddressWire.weighted_append,
      AddressWire.weighted_append,AddressWire.weighted_append,AddressWire.weighted_append,
      elementary_weighted _ (ShowKey.elementary a sz j z i),
      elementary_weighted _ (CopyKey.elementary a sz j i),private_price,Nat.mul_zero]
    omega
  simpa only [CopyKey.pass,List.length_finRange] using list_weight (List.finRange U) _ one

theorem gather_weight (v x : ℕ) : (AddressWire.run (Scan.gather a sz j z)).weighted v x 0 = M*(2*x) := by
  have one (i : Fin M) : (AddressWire.run (Scan.row a sz j z i)).weighted v x 0 = 2*x := by
    rw [Scan.row,AddressWire.weighted_append,AddressWire.weighted_append,
      AddressWire.weighted_append,AddressWire.weighted_append,
      elementary_weighted _ (Seed.elementary a sz j i),
      elementary_weighted _ (code_elementary a sz j z i),shared_price,Nat.mul_zero]
    omega
  simpa only [Scan.gather,Scan.rows,List.length_reverse,List.length_finRange] using
    list_weight (List.finRange M).reverse _ one

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
