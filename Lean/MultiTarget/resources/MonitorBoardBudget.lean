import MonitorBoardCode
import PublicOutputPolynomial
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Detector
open PublicGen QuantumLimitedBitCost
open Figure5LimitedEncoding (bits)
local notation "X" => PublicGen.ofFamily a sz
local notation "d" => placeWidth a sz j

/-- Replace the two literal row sizes by the port width. This allows the
profile to vary in the numerical estimate without hiding a profile-sized
literal in a coefficient. -/
def widthBound : PublicGen.Expr :=
  let row := Expr.port
  let key := 1 + (Expr.seed + Expr.seed)
  let select := Expr.port + Expr.selector (2*Expr.q)
  let ports := Expr.u*Expr.out + 3*(Expr.hash+Expr.out)
  let reserve := Expr.u*Expr.field + Expr.tail
  let memory := Expr.port + Expr.span
  let work := (reserve+1) + (Expr.port+(memory+(Expr.port+3)))
  let hw := (key+row+Expr.slots) + ((1+Expr.addr)+(Expr.payload+(row+work)))
  select + (ports+hw)

def sizeExpr := Expr.ops + 6*Expr.field + 2*Expr.hash
def bitsExpr := sizeExpr * (3+2*((3*widthBound+3)*(23+2*Expr.port)))

private theorem row_le (a b c l e f r r' s : ℕ) (h : r ≤ r') :
    a+(b+((c+r+s)+(l+(e+(r+f)))) ) ≤
      a+(b+((c+r'+s)+(l+(e+(r'+f)))) ) := by omega

theorem width_le : d ≤ widthBound.eval X j := by
  have h : rowBits p ≤ portWidth p := by unfold portWidth;omega
  exact row_le
    ((Expr.port + Expr.selector (2*Expr.q)).eval X j)
    ((Expr.u*Expr.out + 3*(Expr.hash+Expr.out)).eval X j)
    ((1+(Expr.seed+Expr.seed)).eval X j)
    ((1+Expr.addr).eval X j) (Expr.payload.eval X j)
    (((Expr.u*Expr.field+Expr.tail+1)+(Expr.port+((Expr.port+Expr.span)+(Expr.port+3)))).eval X j)
    (rowBits p) (portWidth p) (Expr.slots.eval X j) h

private theorem width_numbers :
    widthBound.sumCoeffs = 70356342 ∧ widthBound.degree = 10 := by decide

private theorem size_numbers :
    sizeExpr.sumCoeffs = 479437 ∧ sizeExpr.degree = 6 := by decide

private theorem bits_numbers :
    bitsExpr.sumCoeffs = 5059715104271961 ∧ bitsExpr.degree = 17 := by decide

variable (idx : Option ℕ) (m : ℕ)

theorem width_bound (h : Expr.Covers X j m) : d ≤ 70356342*m^10 := by
  have le := Expr.majorize X j m h widthBound
  rw [width_numbers.1,width_numbers.2] at le
  exact (width_le a sz j).trans le

theorem size_bound (h : Expr.Covers X j m) : size p W U cap Q ≤ 479437*m^6 := by
  have le := Expr.majorize X j m h sizeExpr
  rw [size_numbers.1,size_numbers.2] at le
  exact le

theorem printed (h : Expr.Covers X j m) :
    (code a sz j z idx).length ≤ 479437*m^6 ∧
    (AddressWire.Binary.encode (code a sz j z idx)).length ≤ 5059715104271961*m^17 := by
  have le := Expr.majorize X j m h bitsExpr
  rw [bits_numbers.1,bits_numbers.2] at le
  have cap_le : AddressWire.Binary.lineCap p d ≤ AddressWire.Binary.lineCap p (widthBound.eval X j) := by
    have key := width_le a sz j
    unfold AddressWire.Binary.lineCap
    gcongr
  exact ⟨(length a sz j z idx).trans (size_bound a sz j m h),
    (encoded a sz j z idx).trans ((Nat.mul_le_mul_left _ cap_le).trans le)⟩

private theorem tariff {p : Profile} {t m : ℕ} (pos : 1 ≤ m)
    (hp : portWidth p ≤ m) (ht : t ≤ m) :
    AddressWire.rate p t ≤ 81*m^4 ∧ queryWork t (bits p) ≤ 45*m^4 ∧
    PrivateCoins.seedBits t (bits p) ≤ 2*m^2 := by
  have hb : bits p ≤ m := by unfold portWidth at hp;omega
  have hs : 8*p.seedSEBytes ≤ m := by unfold portWidth keyBits at hp;omega
  have a := Nat.pow_le_pow_right pos (show 1 ≤ 4 by decide)
  have b := Nat.pow_le_pow_right pos (show 2 ≤ 4 by decide)
  have c := Nat.pow_le_pow_right pos (show 3 ≤ 4 by decide)
  simp only [pow_one] at a
  have hq : queryWork t (bits p) ≤ 45*m^4 := by
    calc
      _ ≤ queryWork m m := by unfold queryWork;gcongr
      _ ≤ _ := by unfold queryWork;ring_nf;omega
  refine ⟨?_,hq,?_⟩
  · unfold AddressWire.rate localRate
    omega
  · rw [PrivateCoins.seedBits,pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hb

theorem resources (h : Expr.Covers X j m) (t : ℕ) (ht : t ≤ m) :
    AddressWire.time p t (size p W U cap Q) ≤ 38834400*m^10 ∧
    AddressWire.space p (d+1) t ≤ 70356397*m^10 := by
  have hp : portWidth p ≤ m := h.param .port
  have ex : AddressWire.extra p ≤ m := by unfold AddressWire.extra; unfold portWidth at hp;omega
  have hw := width_bound a sz j m h
  have ha := Nat.pow_le_pow_right h.pos (show 1 ≤ 10 by decide)
  have hb := Nat.pow_le_pow_right h.pos (show 2 ≤ 10 by decide)
  have hc := Nat.pow_le_pow_right h.pos (show 4 ≤ 10 by decide)
  simp only [pow_one] at ha
  have pos := h.pos
  obtain ⟨r,q,s⟩ := tariff h.pos hp ht
  constructor
  · refine (Nat.add_le_add s (Nat.add_le_add_right (Nat.mul_le_mul
      (size_bound a sz j m h) r) 1)).trans ?_
    ring_nf
    omega
  · unfold AddressWire.space AddressWire.width
    omega

theorem primitive_bounds (h : Expr.Covers X j m) (t : ℕ) (ht : t ≤ m) :
    PrivateCoins.seedBits t (bits p) + AddressWire.bill t (code a sz j z idx) ≤ 38834400*m^10 ∧
    Storage.bits (AddressWire.Space p (d+1)) + (portWidth p+1) + Horner.scratch p (2*t) +
      PrivateCoins.seedBits t (bits p) ≤ 70356397*m^10 := by
  obtain ⟨a₁,b₁⟩ := charged a sz j z idx t
  obtain ⟨a₂,b₂⟩ := resources a sz j m h t ht
  exact ⟨a₁.trans a₂,b₁.trans b₂⟩

theorem polynomial {t : ℕ → ℕ} (ht : Poly t) :
    (Poly fun i => AddressWire.time p (t i) (size p (widths i) (users i) (caps i) (a.uniform.time i))) ∧
      Poly fun i => AddressWire.space p (placeWidth a sz i + 1) (t i) :=
  AddressWire.polynomial (P:=fun _ => p) (Poly.const _) ((placeWidth_poly a sz).add (Poly.const 1))
    ht (sizeExpr.good (fixed_input X)).value

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
