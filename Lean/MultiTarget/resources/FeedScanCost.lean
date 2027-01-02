import FeedRow
import RouteMarkCost
import SelectPriceWire

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
open AddressWire.Binary (lineCap encode_le)
open SelectScan.Price (sharedWires shared_price)
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "M" => 2*(Q+Q)+2
local notation "frag" => scanFragment a sz j z
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth pool

/-! Bounds for a flat sequence. Each expansion costs one query and two
    switched traversals in addition to its wire transfers. The charge
    excludes the single final identity of the enclosing list. -/
def rowLength (_a : Source.Family p users widths) (j : ℕ) := 2*(gates p + sharedWires p) + Route.gateCap p (users j)
def rowTime (_a : Source.Family p users widths) (j : ℕ) := 2*(gates p + (sharedWires p + 6*(8*p.seedSEBytes))) + Route.gateCap p (users j)
def rowBinary := rowLength a j * lineCap p (width a sz j)

def scanLength := M * rowLength a j
def scanTime := M * rowTime a j
def scanBits := scanLength a j * lineCap p (width a sz j)

theorem row_cost (i : Fin M) (fee : ℕ) :
    (row a sz j z i).length ≤ rowLength a j ∧
    AddressWire.charge fee (row a sz j z i) ≤ rowTime a j ∧
    (AddressWire.Binary.encode (row a sz j z i)).length ≤ rowBinary a sz j := by
  obtain ⟨mark,bill,_,_⟩ := Route.physical a sz j z i fee
  obtain ⟨query,len⟩ := OracleKernel.scan_exact a sz j z fee
  have cap : (row a sz j z i).length ≤ rowLength a j := by
    simp only [row,List.length_append,lift_length,len,length,rowLength,sharedWires]
    omega
  refine ⟨cap,?_,(encode_le _).trans (Nat.mul_le_mul_right _ cap)⟩
  simp only [row,AddressWire.charge_append,lift_charge,query,bill,rowTime,sharedWires,
    elementary_charge _ (elementary a sz j i) fee,length]
  omega

theorem gather_cost (fee : ℕ) :
    (gather a sz j z).length ≤ scanLength a j ∧
    AddressWire.charge fee (gather a sz j z) ≤ scanTime a j ∧
    (AddressWire.Binary.encode (gather a sz j z)).length ≤ scanBits a sz j := by
  have cap : (gather a sz j z).length ≤ scanLength a j := by
    have e := flat_bound (List.finRange M).reverse (row a sz j z)
      (fun i => (row_cost a sz j z i fee).1)
    rw [List.length_reverse,List.length_finRange] at e
    exact e
  refine ⟨cap,?_,(encode_le _).trans (Nat.mul_le_mul_right _ cap)⟩
  have bound (is : List (Fin M)) : AddressWire.charge fee (rows a sz j z is) ≤
      is.length * rowTime a j := by
    induction is with
    | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl 0
    | cons i is ih =>
      rw [rows_cons,AddressWire.charge_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add ih (row_cost a sz j z i fee).2.1
  have h := bound (List.finRange M)
  rw [List.length_finRange] at h
  exact h

omit hu hc in
theorem scan_poly :
    Poly (rowLength a) ∧ Poly (rowTime a) ∧ Poly (rowBinary a sz) ∧
    Poly (scanLength a) ∧ Poly (scanTime a) ∧ Poly (scanBits a sz) := by
  obtain ⟨wd,_,g,_⟩ := dimensions a sz
  have line := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  have r := (Poly.const (2*(gates p + sharedWires p))).add g
  have t := (Poly.const (2*(gates p + (sharedWires p + 6*(8*p.seedSEBytes))))).add g
  have q := a.uniform.polynomial
  have count := ((Poly.const 2).mul (q.add q)).add (Poly.const 2)
  exact ⟨r,t,r.mul line,count.mul r,count.mul t,(count.mul r).mul line⟩

private theorem private_add {n : ℕ} (xs ys : List (AddressWire.Instr p n)) :
    (AddressWire.run (xs ++ ys)).calls =
    (AddressWire.run xs).calls + (AddressWire.run ys).calls := by
  rw [Program.weighted_calls,Program.weighted_calls,Program.weighted_calls,AddressWire.weighted_append]

private theorem shared_add {t n : ℕ} (coin : Coins p t) (xs ys : List (AddressWire.Instr p n)) :
    (AddressWire.compile coin (xs ++ ys)).queries =
    (AddressWire.compile coin xs).queries + (AddressWire.compile coin ys).queries := by
  rw [AddressWire.queries,AddressWire.queries,AddressWire.queries,AddressWire.weighted_append]

theorem row_queries (i : Fin M) {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (row a sz j z i)).calls = 0 ∧
    (AddressWire.compile coin (row a sz j z i)).queries = 2 := by
  obtain ⟨fs,ft⟩ := no_queries a sz j i coin
  obtain ⟨ms,mt⟩ := Route.no_queries a sz j z i coin
  obtain ⟨ls,lt⟩ := lift_queries a sz j (frag).code coin
  have priv : (AddressWire.run (frag).code).calls = 0 := by
    rw [Program.weighted_calls,shared_price,Nat.mul_zero,Nat.add_zero]
  have pub : (AddressWire.compile coin (frag).code).queries = 1 := by
    rw [AddressWire.queries,shared_price,Nat.mul_zero,Nat.add_zero]
  rw [row,private_add,private_add,private_add,private_add,shared_add,shared_add,shared_add,shared_add,
      fs,ft,ms,mt,ls,lt,priv,pub]
  exact ⟨rfl,rfl⟩

theorem gather_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (gather a sz j z)).calls = 0 ∧
    (AddressWire.compile coin (gather a sz j z)).queries = 2*M := by
  have counts (is : List (Fin M)) :
      (AddressWire.run (rows a sz j z is)).calls = 0 ∧
      (AddressWire.compile coin (rows a sz j z is)).queries = 2*is.length := by
    induction is with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is ih =>
      obtain ⟨s,t⟩ := row_queries a sz j z i coin
      rw [rows_cons,private_add,shared_add,ih.1,ih.2,s,t,List.length_cons,Nat.mul_succ]
      exact ⟨rfl,rfl⟩
  have h := counts (List.finRange M)
  rw [List.length_finRange] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
