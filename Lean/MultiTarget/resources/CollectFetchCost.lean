import CollectFetch
import CollectAsk
import CollectCost
import FeedScanCost

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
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
open private Feed.private_add Feed.shared_add from FeedScanCost
local notation "U" => users j
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth pool

/-! Each digest uses two presentations, two direct calls and one bank update.
    The charge excludes the final identity of the enclosing flat list. -/
def fetchLength (p : Profile) := 2*(Present.gates p + askLength p) + gates p
def fetchTime (p : Profile) (fee : ℕ) := 2*(Present.gates p + askCharge p fee) + gates p
def fetchBits := fetchLength p * lineCap p (width a sz j)
def passLength (_a : Source.Family p users widths) (j : ℕ) := users j * fetchLength p
def passTime (_a : Source.Family p users widths) (j fee : ℕ) := users j * fetchTime p fee
def passBits := passLength a j * lineCap p (width a sz j)

private theorem pieces (i : Fin U) :
    fetch a sz j z i =
      (Present.code a sz j z i ++ ask a sz j z) ++ code a sz j i ++
      (ask a sz j z ++ Present.code a sz j z i) := rfl

theorem fetch_exact (i : Fin U) (fee : ℕ) :
    (fetch a sz j z i).length =
      2*((Present.code a sz j z i).length + askLength p) + gates p ∧
    AddressWire.charge fee (fetch a sz j z i) =
      2*((Present.code a sz j z i).length + askCharge p fee) + gates p := by
  obtain ⟨query,len⟩ := ask_exact a sz j z fee
  have cp := elementary_charge _ (Present.elementary a sz j z i) fee
  have cc := elementary_charge _ (elementary a sz j i) fee
  simp only [pieces,List.length_append,AddressWire.charge_append,query,len,cp,cc,length]
  omega

theorem fetch_cost (i : Fin U) (fee : ℕ) :
    (fetch a sz j z i).length ≤ fetchLength p ∧
    AddressWire.charge fee (fetch a sz j z i) ≤ fetchTime p fee ∧
    (AddressWire.Binary.encode (fetch a sz j z i)).length ≤ fetchBits a sz j := by
  obtain ⟨len,price⟩ := fetch_exact a sz j z i fee
  have bound (n : ℕ) := Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Present.bound a sz j z i) n)) (gates p)
  have cap := len.le.trans (bound (askLength p))
  exact ⟨cap,price.le.trans (bound (askCharge p fee)),
    (encode_le _).trans (Nat.mul_le_mul_right _ cap)⟩

theorem pass_cost (fee : ℕ) :
    (pass a sz j z).length ≤ passLength a j ∧
    AddressWire.charge fee (pass a sz j z) ≤ passTime a j fee ∧
    (AddressWire.Binary.encode (pass a sz j z)).length ≤ passBits a sz j := by
  have cap : (pass a sz j z).length ≤ passLength a j := by
    have e := flat_bound (List.finRange U) (fetch a sz j z)
      (fun i => (fetch_cost a sz j z i fee).1)
    rw [List.length_finRange] at e
    exact e
  refine ⟨cap,?_,(encode_le _).trans (Nat.mul_le_mul_right _ cap)⟩
  have bound (is : List (Fin U)) :
      AddressWire.charge fee (is.flatMap (fetch a sz j z)) ≤ is.length * fetchTime p fee := by
    induction is with
    | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl 0
    | cons i is ih =>
      rw [List.flatMap_cons,AddressWire.charge_append,List.length_cons,Nat.succ_mul,
        Nat.add_comm (is.length * _)]
      exact Nat.add_le_add (fetch_cost a sz j z i fee).2.1 ih
  have h := bound (List.finRange U)
  rw [List.length_finRange] at h
  exact h

omit hu hc in
theorem pass_poly {f : ℕ → ℕ} (hf : Poly f) :
    Poly (passLength a) ∧ Poly (fun j => passTime a j (f j)) ∧ Poly (passBits a sz) := by
  obtain ⟨wd,_,g,_⟩ := dimensions a sz
  have line := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  have t := ((Poly.const 2).mul ((Poly.const (Present.gates p)).add (askCharge_poly p hf))).add g
  have len := sz.polynomial.1.mul (Poly.const (fetchLength p))
  exact ⟨len,sz.polynomial.1.mul t,len.mul line⟩

theorem fetch_queries (i : Fin U) {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (fetch a sz j z i)).calls = 2 ∧
    (AddressWire.compile coin (fetch a sz j z i)).queries = 0 := by
  obtain ⟨ps,pt⟩ := Present.no_queries a sz j z i coin
  obtain ⟨cs,ct⟩ := no_queries a sz j i coin
  obtain ⟨as₀,at₀⟩ := ask_queries a sz j z coin
  rw [pieces,Feed.private_add,Feed.private_add,Feed.private_add,Feed.private_add,
    Feed.shared_add,Feed.shared_add,Feed.shared_add,Feed.shared_add,
    ps,pt,cs,ct,as₀,at₀]
  exact ⟨rfl,rfl⟩

theorem pass_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (pass a sz j z)).calls = 2*U ∧
    (AddressWire.compile coin (pass a sz j z)).queries = 0 := by
  have counts (is : List (Fin U)) :
      (AddressWire.run (is.flatMap (fetch a sz j z))).calls = 2*is.length ∧
      (AddressWire.compile coin (is.flatMap (fetch a sz j z))).queries = 0 := by
    induction is with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is ih =>
      obtain ⟨s,t⟩ := fetch_queries a sz j z i coin
      rw [List.flatMap_cons,Feed.private_add,Feed.shared_add,ih.1,ih.2,s,t,
        List.length_cons,Nat.mul_succ, Nat.add_comm (2 * is.length)]
      exact ⟨rfl,rfl⟩
  have h := counts (List.finRange U)
  rw [List.length_finRange] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
