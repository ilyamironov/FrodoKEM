import SelectPriceWire
import SelectProgram

/-! Leaf counts on the common address register. Each pass has three
lifted permutations per user and per slot, one spread and two terminal
identities. Every invoked fragment has its own final identity. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.Price
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 440000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth

def slots (q : ℕ) := 2*(q+q)+2
def lifts (u q : ℕ) := 6*u + 6*slots q + 2
def locals (p : Profile) (u q len : ℕ) :=
  lifts u q + 4 + 4*u*privateWires p + 4*slots q*sharedWires p + (len+1)

variable {p : Profile} {t : ℕ} {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) (j : ℕ) [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
    (z : Packet p (users j) (caps j)) (mode : AddressWire.Mode p (placeWidth a sz j))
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
local notation "U" => users j
local notation "Q" => a.uniform.time j
local notation "M" => 2*(Q+Q)+2
local notation "L" => locals p U Q (List.length W)
local notation "ideal" => program a sz j z AddressWire.run
variable (coin : Coins p t)
local notation "physical" => program a sz j z (AddressWire.seeded coin)

theorem fetch_price (is : List (Fin U)) (v x y : ℕ) :
    (fetchAll a sz j z mode is).weighted v x y =
      is.length*(3*y+2*(mode (priv).code).weighted v x y)+y := by
  induction is with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.zero_add]; rfl
  | cons i is ih =>
    let price := (mode (priv).code).weighted v x y
    change y+(price+(y+(price+y)))+(fetchAll a sz j z mode is).weighted v x y = _
    rw [ih,List.length_cons,Nat.succ_mul is.length]
    unfold price
    omega

theorem rows_price (is : List (Fin M)) (v x y : ℕ) :
    (rows a sz j z mode is).weighted v x y =
      is.length*(3*y+2*(mode (pub).code).weighted v x y)+y := by
  induction is with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.zero_add]; rfl
  | cons i is ih =>
    let price := (mode (pub).code).weighted v x y
    change (rows a sz j z mode is).weighted v x y + (y+(price+(y+(price+y)))) = _
    rw [ih,List.length_cons,Nat.succ_mul is.length]
    unfold price
    omega

theorem breakdown (v x y : ℕ) :
    (program a sz j z mode).weighted v x y =
      4*U*(mode (priv).code).weighted v x y + 4*M*(mode (pub).code).weighted v x y +
        (lifts U Q+4)*y + (mode W).weighted v x y := by
  let go := (prepare a sz j z mode).weighted v x y
  change go + ((mode W).weighted v x y + go) = _
  have e : go = (fetchAll a sz j z mode (List.finRange U)).weighted v x y +
      ((rows a sz j z mode (List.finRange M)).weighted v x y + y) := rfl
  rw [e,fetch_price,rows_price,List.length_finRange,List.length_finRange,lifts,slots]
  ring

theorem ideal_price (v x y : ℕ) :
    (ideal).weighted v x y = 4*U*v + 4*M*x + L*y := by
  rw [breakdown,private_price,shared_price,history_price,locals]
  unfold lifts slots
  ring

theorem seeded_price (v x y : ℕ) :
    (physical).weighted v x y = 4*M*x + (4*U+L)*y := by
  rw [breakdown,seeded_eq,seeded_eq,seeded_eq,private_price,shared_price,history_price,locals]
  unfold lifts slots
  ring

theorem ideal_calls (h : Tape p) :
    (ideal).calls = 4*U ∧ ((ideal).lower h).queries = 4*M ∧
      ((ideal).lower h).locals = 4*U + L := by
  rw [Program.weighted_calls,Shared.Circuit.queries,Shared.Circuit.locals,
    Program.weighted_lower,Program.weighted_lower,ideal_price,ideal_price,ideal_price]
  simp

theorem seeded_calls (h : Tape p) :
    (physical).calls = 0 ∧ ((physical).lower h).queries = 4*M ∧
      ((physical).lower h).locals = 4*U + L := by
  rw [Program.weighted_calls,Shared.Circuit.queries,Shared.Circuit.locals,
    Program.weighted_lower,Program.weighted_lower,seeded_price,seeded_price,seeded_price]
  simp

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.Price
