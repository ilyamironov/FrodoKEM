import JointPrice
import JointBody
import JoinPrint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Free.Aux p U × Port p × P
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "aligned" => BitRecord.Select.aligned p
local notation "alg" => Free.prefixGate cx W Q k₀ ℓ (d:=2*Q) le_rfl z aligned le_rfl
local notation "emb" => fun x => Route.pad a sz j (Wired.embed a sz j z (initial p N,x))
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
attribute [local irreducible] placeWidth Route.pool

open Figure5LimitedEncoding (bits)
local notation "m₀" => printer a sz
local notation "tail₀" => suffix a sz j z
local notation "M" => 2*(Q+Q)+2

theorem extra_bound (t y : ℕ) :
    Item.localCount tail₀ ≤ prefixFixed p W Q + 36 ∧
    Item.price p (d₀+1) t y tail₀ ≤ extraTime p W Q t y := by
  have len : Item.localCount tail₀ ≤ prefixFixed p W Q + 36 := by
    rw [Item.localCount,ordered,tags_length]
    have bound := suffix_bound a sz j z
    omega
  refine ⟨len,?_⟩
  rw [Item.price,ordered]
  exact Nat.add_le_add (Nat.mul_le_mul_right y len) (Item.fee_bound _ _ _)

theorem calls {t : ℕ} (c : Coins p t) :
    (middle a sz j z AddressWire.run).calls = 4*U + 20 ∧
    (middle a sz j z (AddressWire.seeded c)).weighted 0 1 0 = 4*M + 4 ∧
    (middle a sz j z (AddressWire.seeded c)).calls = 0 := by
  obtain ⟨priv,pub⟩ := Flat.queries a sz j z c
  constructor
  · rw [middle,Item.combine,Program.calls,priv,Program.weighted_calls,Item.weigh_logical]
  constructor
  · rw [middle,Item.combine,Program.weighted,Item.weigh_seeded]
    exact congrArg (· + 4) pub
  · rw [middle,Item.combine,Program.calls,Program.weighted_calls,Program.weighted_calls,
      Item.weigh_seeded]
    change (AddressWire.compile c flat).charge 0 0 + _ = _
    rw [Shared.Circuit.price,Shared.classicalWork]
    simp

def totalTime (t y : ℕ) :=
  clock a sz j + Shadow.setup p t + (Flat.runTime a j t + 1) + extraTime p W Q t y

def totalSpace (t room : ℕ) :=
  printSpace a sz j + registerCap a sz j + Collect.reserve p t + room

/-- The tariff y prices one unmerged fixed unitary, including the lifting
and recoding operations. The allowance room is for their implementations
and descriptions. Neither is inferred from the query count. -/
theorem budget (t y room : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    machine.machine.states + machine.time j + Shadow.setup p t + AddressWire.bill t flat +
      Item.price p (d₀+1) t y tail₀ ≤ totalTime a sz j t y ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length + Storage.bits reg +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) + room ≤
      totalSpace a sz j t room := by
  obtain ⟨_,_,_,_,clk,_,cap,space⟩ := printed a sz j z tail₀ (ordered a sz j z)
  obtain ⟨_,cost,_,size⟩ := Flat.physical a sz j z t
  refine ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right clk.le _)
    (Nat.add_le_add_right cost 1)) (extra_bound a sz j z t y).2,cap,?_⟩
  intro k hk
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (space k hk) size)
    (Collect.reserve_le p t)) room

theorem uniform {t y room : ℕ → ℕ} (ht : Poly t) (hy : Poly y) (hr : Poly room) :
    Poly (m₀).time ∧ Poly (binaryCap a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun n => totalTime a sz n (t n) (y n)) ∧
    Poly (fun n => totalSpace a sz n (t n) (room n)) := by
  obtain ⟨pr,clk,bin,mem⟩ := print_poly a sz
  obtain ⟨_,_,_,_,size,_⟩ := Flat.uniform a sz ht
  obtain ⟨_,tm,_⟩ := Flat.dimensions a sz ht
  obtain ⟨tmp,setup⟩ := Collect.reserve_poly p ht
  have fixed := prefix_poly p (UniformCircuit.Routine.Streaming.unary_poly a.widthGen)
    a.uniform.polynomial
  have oracle := (finite_coins ht (Poly.const (bits p))).1
  have extra : Poly (fun n => extraTime p (widths n) (a.uniform.time n) (t n) (y n)) :=
    (((fixed.add (Poly.const 36)).mul hy).add (((Poly.const 20).mul oracle).add (Poly.const _)))
  exact ⟨pr,bin,size,((clk.add setup).add (tm.add (Poly.const 1))).add extra,
    ((mem.add size).add tmp).add hr⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
