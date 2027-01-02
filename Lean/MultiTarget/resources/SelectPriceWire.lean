import MonitorOracleCharge
import AddressAssembly
import SelectWriteCommon
import SelectWriteCost

/-! Exact weighted costs for individual addressed fragments, including
the identity at the end of each wire list. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.Price
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open AddressWire (Instr weighted_append)
open OracleKernel (startMask direct_placed scan_placed directSrc directDst scanSrc scanDst)
open OracleKernel.Start (weight)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 150000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
variable {p : Profile} {n w t : ℕ}

theorem seeded_eq (coin : Coins p t) (xs : List (Instr p (w+1))) (v x y : ℕ) :
    (AddressWire.seeded coin xs).weighted v x y = (AddressWire.run xs).weighted y x y := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    have eq : (AddressWire.physical coin g).charge x y = g.lower.weighted y x y := by
      cases g with
      | legacy op => exact Program.weighted_lower _ _ x y
      | _ => rfl
    exact congrArg₂ Nat.add eq ih

private theorem split (xs : List (Instr p w)) (v x y : ℕ) :
    (AddressWire.run xs).weighted v x y + (AddressWire.run xs).weighted y y 0 =
      (AddressWire.run xs).weighted v x 0 + (xs.length+1)*y := by
  induction xs with
  | nil => change y+0=0+(0+1)*y; omega
  | cons g xs ih =>
    have head : g.lower.weighted v x y + g.lower.weighted y y 0 =
        g.lower.weighted v x 0 + y := by
      cases g with
      | legacy op => cases op <;> first | rfl | exact (Nat.add_zero _).trans (Nat.zero_add _).symm
      | _ => first | rfl | exact (Nat.add_zero _).trans (Nat.zero_add _).symm
    rw [AddressWire.run,Program.weighted,Program.weighted,Program.weighted,List.length_cons,
      Nat.succ_mul]
    omega

private theorem mask_zero (r : Bits n) (p : Profile) (v x : ℕ) :
    (AddressWire.run (AddressWire.Mask.code p r)).weighted v x 0 = 0 := by
  unfold AddressWire.Mask.code
  induction AddressWire.Mask.selected r with
  | nil => rfl
  | cons a l ih => exact (Nat.zero_add _).trans ih

private theorem transfer_zero (f : Fin n → AddressWire.Pin p) (s : Fin n → Fin w)
    (l : List (Fin n)) (v x : ℕ) :
    (AddressWire.run (AddressWire.transfers f s l)).weighted v x 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (Nat.zero_add _).trans ih

private theorem wrapped {v x k : ℕ} {a b : List (Instr p w)}
    (left : (AddressWire.run a).weighted v x 0 = 0)
    (mid : (AddressWire.run b).weighted v x 0 = k) :
    (AddressWire.run (a ++ b ++ a)).weighted v x 0 = k := by
  erw [weighted_append,weighted_append,left,mid,Nat.zero_add]

private theorem hash (s : Fin (bits p) → Fin w) (b : Fin (p.secBytes*8) ↪ Fin w) (v x : ℕ) :
    (AddressWire.run (AddressWire.Bridge.lookupH (p:=p) s b)).weighted v x 0 = v := by
  have e := (AddressWire.Bridge.exchange_cost (StructPort.hashRouter p) b 0).2.2 v x
  have u := transfer_zero (p:=p) Sum.inr s (List.finRange _) v x
  have k : (AddressWire.run [Instr.queryH (p:=p) (w:=w)]).weighted v x 0 = v :=
    Nat.add_zero _
  exact wrapped e (wrapped u k)

private theorem sharedLookup (s : Fin (keyBits p) → Fin w) (b : Fin (rowBits p) ↪ Fin w) (v x : ℕ) :
    (AddressWire.run (AddressWire.Bridge.lookupT (p:=p) s b)).weighted v x 0 = x := by
  have e := (AddressWire.Bridge.exchange_cost (StructPort.sharedRouter p) b 0).2.2 v x
  have u := transfer_zero (p:=p) Sum.inl s (List.finRange _) v x
  have k : (AddressWire.run [Instr.queryT (p:=p) (w:=w)]).weighted v x 0 = x :=
    Nat.add_zero _
  exact wrapped e (wrapped u k)

def privateWires (p : Profile) := 6*(p.secBytes*8)+2*bits p+1+2*weight p
def sharedWires (p : Profile) := 6*rowBits p+2*keyBits p+1+2*weight p

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) (j : ℕ) [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
    (z : Packet p (users j) (caps j))
open QuantumChallengeCell
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "priv" => directFragment a sz j z
local notation "pub" => scanFragment a sz j z
local notation "W" => SelectWrite.code a sz j

theorem private_price (v x y : ℕ) :
    (AddressWire.run (priv).code).weighted v x y = v + privateWires p * y := by
  have eq (v x : ℕ) : (AddressWire.run (priv).code).weighted v x 0 = v := by
    have mask : (AddressWire.run (startMask a sz j z)).weighted v x 0 = 0 :=
      mask_zero (AddressWire.Plan.pad (layoutBoard a sz j) (Compact.run a sz j z).initial) p v x
    have lookup : (AddressWire.run (OracleKernel.direct a sz j).code).weighted v x 0 = v :=
      hash (p:=p) (directSrc a sz j) (directDst a sz j) v x
    exact wrapped mask lookup
  have e := split (priv).code v x y
  have h : (priv).code.length = privateWires p := (OracleKernel.direct_exact a sz j z 0).2
  rw [eq,eq,h,Nat.succ_mul (privateWires p) y] at e
  omega

theorem shared_price (v x y : ℕ) :
    (AddressWire.run (pub).code).weighted v x y = x + sharedWires p * y := by
  have eq (v x : ℕ) : (AddressWire.run (pub).code).weighted v x 0 = x := by
    have mask : (AddressWire.run (startMask a sz j z)).weighted v x 0 = 0 :=
      mask_zero (AddressWire.Plan.pad (layoutBoard a sz j) (Compact.run a sz j z).initial) p v x
    have lookup : (AddressWire.run (OracleKernel.scan a sz j).code).weighted v x 0 = x :=
      sharedLookup (p:=p) (scanSrc a sz j) (scanDst a sz j) v x
    exact wrapped mask lookup
  have e := split (pub).code v x y
  have h : (pub).code.length = sharedWires p := (OracleKernel.scan_exact a sz j z 0).2
  rw [eq,eq,h,Nat.succ_mul (sharedWires p) y] at e
  omega

def historyBound (p : Profile) (w q : ℕ) :=
  2*q*(225*BitRecord.gateBound (Physical.entryWidth p w))

theorem history_le (fee : ℕ) :
    (W).length ≤ historyBound p (widths j) (a.uniform.time j) ∧
      AddressWire.charge fee W ≤ historyBound p (widths j) (a.uniform.time j) := by
  unfold SelectWrite.code
  exact ⟨(SelectWrite.Board.cost _ _ _ fee 0 0).1,(SelectWrite.Board.cost _ _ _ fee 0 0).2.1⟩

theorem history_price (v x y : ℕ) :
    (AddressWire.run W).weighted v x y = ((W).length+1)*y := by
  have eq (v x : ℕ) : (AddressWire.run W).weighted v x 0 = 0 := by
    unfold SelectWrite.code
    exact (SelectWrite.Board.cost _ _ _ 0 v x).2.2
  have e := split W v x y
  rw [eq,eq,Nat.add_zero,Nat.zero_add] at e
  exact e

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.Price
