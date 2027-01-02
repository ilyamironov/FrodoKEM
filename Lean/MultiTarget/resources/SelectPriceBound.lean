import SelectPrice
import SelectCostBound

/-! Repricing the seeded common-register program. Wire fragments pay
their measured primitive bills. Shared calls cost x each, and y is a
residual tariff per lifted permutation. The probe arithmetic in those
permutations is charged separately. The history sweep is paid once.

The standalone convention prices one shared query at one step and a
lift at the square of the work width. This is an explicit model tariff
for the remaining local routing. It does not certify a decomposition
of an arbitrary lifted permutation into elementary gates. We use 4u as
the coefficient parameter for this single selection and charge matrix
preparation, the coefficient bank and the multiplication tensor once. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.Price
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5LimitedEncoding (bits)
open OracleKernel.Start (weight)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 620000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth

def setup (p : Profile) (u t : ℕ) := u*p.n*rowPrice p + Shadow.setup p t

theorem setup_exact {p : Profile} {u : ℕ} (A : Oracle p) (pk : Fin u → Pub p) (t : ℕ) :
    (MatrixOracle.Port.fill A pk).perm (MatrixOracle.Port.blank p,MatrixOracle.empty p u) =
      (MatrixOracle.Port.blank p,MatrixOracle.registered A pk) ∧
    (MatrixOracle.Port.fill A pk).aux = 0 ∧
    (MatrixOracle.Port.fill A pk).gates + (seedBits t (bits p) + ((bits p)^3+1)) =
      setup p u t := by
  obtain ⟨time,room⟩ := MatrixOracle.Port.fill_cost A pk
  exact ⟨MatrixOracle.Port.fill_clean A pk,Nat.eq_zero_of_le_zero room,
    congrArg (fun r => r+Shadow.setup p t) time⟩

def bound (p : Profile) (w u q t x y : ℕ) :=
  4*u*(privateWires p + queryWork t (bits p)) +
    4*slots q*(sharedWires p + 6*(8*p.seedSEBytes) + x) +
    (lifts u q*y + 4) + (historyBound p w q + 1)

def time (p : Profile) (w u q t x y : ℕ) :=
  setup p u t + bound p w u q t x y + 2*SelectCost.probeBound p u q 0 1

def space (p : Profile) (u q d t : ℕ) :=
  AddressWire.space p (d+1) t + ((bits p)^3+1) + addressBits p + SelectCost.scanSpace p u q

variable {p : Profile} {t : ℕ} {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) (j : ℕ) [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
    (z : Packet p (users j) (caps j))
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "priv" => directFragment a sz j z
local notation "pub" => scanFragment a sz j z
local notation "write₀" => SelectWrite.code a sz j
local notation "W" => widths j
local notation "U" => users j
local notation "Q" => a.uniform.time j
local notation "M" => 2*(Q+Q)+2
local notation "K" => SynthField.need p W
local notation "L" => WideRead.Board.reserve p W U (caps j) Q
local notation "S" => Coherent.Synth.Stack p W U Q K L
local notation "D" => Val (addressWidth p) → Bool
local notation "cx" => BitRecord.Select.direct p
variable (coin : Coins p t) (T : Table p)
local notation "physical" => program a sz j z (AddressWire.seeded coin)
local notation "work" => Coherent.Synth.probeWork cx W Q K L coin T z

/-- A fragment bill includes a final identity. Replace the single shared
call's unit cost by x, so its bill is precisely charge + x. -/
def execution (t x y : ℕ) :=
  4*U*AddressWire.bill t (priv).code +
    4*M*(AddressWire.charge t (pub).code + x) +
    (lifts U Q*y + 4) + AddressWire.bill t write₀

/-- Remove exactly the private leaves, lifted permutations and history
instructions when replacing them by their primitive charges. -/
theorem repriced (x y : ℕ) :
    execution a sz j z t x y + (4*U + lifts U Q + (write₀).length) =
      (physical).weighted 0 x 1 +
        (4*U*SelectCost.readGates p t + 4*M*(6*(8*p.seedSEBytes)) +
          lifts U Q*y + AddressWire.charge t write₀) := by
  rw [seeded_price,execution,AddressWire.bill,AddressWire.bill,
    (OracleKernel.direct_exact a sz j z t).1,(OracleKernel.scan_exact a sz j z t).1]
  unfold locals privateWires sharedWires SelectCost.readGates lifts slots
  ring

theorem execution_le (t x y : ℕ) :
    execution a sz j z t x y ≤ bound p W U Q t x y := by
  have h : AddressWire.bill t (priv).code ≤ privateWires p + queryWork t (bits p) := by
    rw [AddressWire.bill,(OracleKernel.direct_exact a sz j z t).1,privateWires]
    have := hash_cost p t
    omega
  have s : AddressWire.charge t (pub).code = sharedWires p + 6*(8*p.seedSEBytes) := by
    rw [(OracleKernel.scan_exact a sz j z t).1,sharedWires]
    omega
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right s.le _))) _)
    (Nat.add_le_add_right (history_le a sz j t).2 _)

theorem charged (x y : ℕ) (before after : S) (dst dst' : D) :
    setup p U t + execution a sz j z t x y +
      (work before dst + work after dst') ≤ time p W U Q t x y := by
  have probe := Coherent.Synth.scan_time_pair cx W Q K L le_rfl coin T z le_rfl
    before after dst dst' 0 1
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at probe
  exact Nat.add_le_add (Nat.add_le_add_left (execution_le a sz j z t x y) _) probe

/-- The matrix bank is included among the scanner inputs. The address
register, private evaluator and scanner are allowed disjoint scratch. -/
theorem space_le (p : Profile) (u q d t : ℕ) :
    Storage.bits (AddressWire.Space p (d+1)) + (portWidth p+1) +
      Horner.scratch p (2*t) + seedBits t (bits p) + ((bits p)^3+1) + addressBits p +
      (u*(MatrixOracle.Cached.copyWidth p+8*p.secBytes+1) + Arithmetic.bodyBits p +
        8*p.saltBytes + Fintype.card (TableBits (slots q) (addressWidth p) (8*p.seedSEBytes)) +
        Fintype.card (Val (addressWidth p)) + SynthScan.buffers p u (slots q)) ≤
      space p u q d t :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (AddressWire.charged ([] : List (AddressWire.Instr p (d+1))) t).2 _) _)
    (SynthScan.space_limit p u _ _)

omit [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)] in
theorem polynomial {R X Y : ℕ → ℕ} (hr : Poly R) (hx : Poly X) (hy : Poly Y) :
    Poly (fun i => time p (widths i) (users i) (a.uniform.time i) (R i) (X i) (Y i)) ∧
    Poly (fun i => space p (users i) (a.uniform.time i) (placeWidth a sz i) (R i)) ∧
    Poly (fun i => lifts (users i) (a.uniform.time i)) ∧
    Poly (fun i => locals p (users i) (a.uniform.time i)
      (historyBound p (widths i) (a.uniform.time i))) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have four := Poly.const 4
  have six := Poly.const 6
  have hu := sz.polynomial.1
  have hq := a.uniform.polynomial
  have hw := UniformCircuit.Routine.Streaming.unary_poly a.widthGen
  have he : Poly (fun i => Physical.entryWidth p (widths i)) :=
    one.add ((one.add (((Poly.const _).add (hw.add one)).add (Poly.const _))).add (Poly.const _))
  have hh := (two.mul hq).mul ((Poly.const 225).mul (SynthField.record_poly he))
  have m := (two.mul (hq.add hq)).add two
  have liftP := ((six.mul hu).add (six.mul m)).add two
  obtain ⟨hash,seedP⟩ := finite_coins hr (Poly.const (bits p))
  have start := ((hu.mul (Poly.const p.n)).mul (Poly.const (rowPrice p))).add
    (seedP.add (Poly.const ((bits p)^3+1)))
  have first := (four.mul hu).mul ((Poly.const (privateWires p)).add hash)
  have second := (four.mul m).mul
    ((Poly.const (sharedWires p+6*(8*p.seedSEBytes))).add hx)
  have run := ((first.add second).add ((liftP.mul hy).add four)).add (hh.add one)
  have probe := SynthScan.probe_polynomial (Poly.const p.n) (Poly.const p.d)
    (Poly.const (8*p.seedSEBytes)) (Poly.const (8*p.secBytes)) (Poly.const (8*p.saltBytes))
    hu m (Poly.const (addressWidth p)) (Poly.const 0) one
  have scan := (SynthScan.polynomial (Poly.const p.n) (Poly.const p.d)
    (Poly.const (8*p.seedSEBytes)) (Poly.const (8*p.secBytes)) (Poly.const (8*p.saltBytes))
    hu m (Poly.const (addressWidth p)) (Poly.const 0) one).2
  have board := (AddressWire.polynomial (P:=fun _ => p) (Poly.const _)
    ((placeWidth_poly a sz).add one) hr one).2
  have localP := (((liftP.add four).add ((four.mul hu).mul (Poly.const (privateWires p)))).add
    ((four.mul m).mul (Poly.const (sharedWires p)))).add (hh.add one)
  exact ⟨(start.add run).add (two.mul probe),
    ((board.add (Poly.const _)).add (Poly.const _)).add scan,liftP,localP⟩

def concreteTime :=
  time p W U Q (4*U) 1 ((placeWidth a sz j+1)^2)

def concreteSpace :=
  space p U Q (placeWidth a sz j) (4*U)

theorem concrete_charged (c : Coins p (4*U)) (before after : S) (dst dst' : D) :
    setup p U (4*U) + execution a sz j z (4*U) 1 ((placeWidth a sz j+1)^2) +
      (Coherent.Synth.probeWork cx W Q K L c T z before dst +
       Coherent.Synth.probeWork cx W Q K L c T z after dst') ≤ concreteTime a sz j :=
  charged a sz j z c T 1 _ before after dst dst'

omit [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)] in
theorem concrete_poly :
    Poly (concreteTime a sz) ∧ Poly (concreteSpace a sz) := by
  have ht := (Poly.const 4).mul sz.polynomial.1
  have hy := ((placeWidth_poly a sz).add (Poly.const 1)).pow 2
  have h := polynomial a sz ht (Poly.const 1) hy
  exact ⟨h.1,h.2.1⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.Price
