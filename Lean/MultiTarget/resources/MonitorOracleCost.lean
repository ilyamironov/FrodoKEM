import MonitorOracle
import MonitorLegacyCounter
import AddressPrintBridgeCost

/-! The transducers for the compact port kernels pay for each computed
pin and each copy of the reply exchange. Bounds include the static
control table and the clock of the code generator. -/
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
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
namespace Compact
open Compact.Placement
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange
namespace OracleKernel
open PublicGen
open UniformCircuit.Routine.Streaming (Counter)
open MatrixOracle.Packed (PacketBits)
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (encode encode_append)
local notation "In" => PacketBits p users caps
local notation "X" => ofFamily a sz
local notation "size" => placeWidth a sz
local notation "script" => UniformCircuit.Routine.Streaming.Script

open UniformCircuit.Routine.Streaming
open AddressWire.Print (Bound lookupPrice meter)
open MatrixOracle.Demand.Binary (stride)

def budget (x : PublicGen.Input) (i : ℕ) :=
  publicStart.price x i + (publicStart+publicKey).price x i +
  privateStart.price x i + (privateStart+Expr.hash).price x i + 2*(portWidth x.p+1)

def tableSize (b : ℕ) := Box.sizeCap b 1

def price (x : PublicGen.Input) (n m i R : ℕ) :=
  let b := budget x i
  lookupPrice n m (stride x.p) (tableSize b) (LengthMeter.clock i b b R) R

variable (d : ℕ)

theorem pin_bound (e : Expr) (k : ℕ) {f : ℕ → ℕ} (eq : ∀ i, f i = e.eval X i+k)
    (i R b : ℕ) (h : e.price X i + 2*(k+1) ≤ b) :
    Bound (pin a sz d e k eq) i R (tableSize b) (LengthMeter.clock i b b R) := by
  let u := ((e+Expr.lit k).gen X).generate
  have fit : BitBudget.Fits u i (e.price X i + 2*(k+1)) :=
    Expr.fits X (e+Expr.lit k) i
  have hs := fit.1.trans h
  have ht := fit.2.trans h
  have hv : (e+Expr.lit k).eval X i ≤ b := by
    have val := u.length i ()
    rw [List.length_replicate] at val
    exact val.trans ht
  constructor
  · refine (Box.findSize_le u.machine 1).trans ?_
    unfold tableSize Box.sizeCap
    gcongr
  · change LengthMeter.clock i (u.time i) ((e+Expr.lit k).eval X i) R ≤ _
    unfold LengthMeter.clock Box.countCost reserve Box.prepCost Box.execCost Box.stepCost
    gcongr

theorem scan_price (i R : ℕ) :
    meter (scanPrint a sz d) i R ≤ price X (keyBits p) (rowBits p) i R := by
  unfold scanPrint price
  apply AddressWire.Print.lookupT_le
  · intro u
    apply pin_bound
    have hk := u.isLt
    unfold budget
    change publicStart.price X i + 2*(u.val+1) ≤
      publicStart.price X i + (publicStart+publicKey).price X i +
      privateStart.price X i + (privateStart+Expr.hash).price X i + 2*(portWidth p+1)
    unfold portWidth
    omega
  · intro u
    apply pin_bound
    have hk := u.isLt
    unfold budget
    change (publicStart+publicKey).price X i + 2*(u.val+1) ≤
      publicStart.price X i + (publicStart+publicKey).price X i +
      privateStart.price X i + (privateStart+Expr.hash).price X i + 2*(portWidth p+1)
    unfold portWidth
    omega

theorem direct_price (i R : ℕ) :
    meter (directPrint a sz d) i R ≤ price X (bits p) (p.secBytes*8) i R := by
  unfold directPrint price
  apply AddressWire.Print.lookupH_le
  · intro u
    apply pin_bound
    have hk := u.isLt
    unfold budget
    change privateStart.price X i + 2*(u.val+1) ≤
      publicStart.price X i + (publicStart+publicKey).price X i +
      privateStart.price X i + (privateStart+Expr.hash).price X i + 2*(portWidth p+1)
    unfold portWidth
    omega
  · intro u
    apply pin_bound
    have hk := u.isLt
    unfold budget
    change (privateStart+Expr.hash).price X i + 2*(u.val+1) ≤
      publicStart.price X i + (publicStart+publicKey).price X i +
      privateStart.price X i + (privateStart+Expr.hash).price X i + 2*(portWidth p+1)
    unfold portWidth
    omega

section Growth
variable {x : ℕ → PublicGen.Input} {N R : ℕ → ℕ}

theorem budget_poly (h : Stable N x) :
    Poly (fun i => budget (x i) (N i)) :=
  ((((Expr.price_poly h publicStart).add (Expr.price_poly h (publicStart+publicKey))).add
    (Expr.price_poly h privateStart)).add (Expr.price_poly h (privateStart+Expr.hash))).add
    ((Poly.const 2).mul ((Param.poly h .port).add (Poly.const 1)))

theorem price_poly (h : Stable N x) (hr : Poly R) {K M : ℕ → ℕ} (hk : Poly K) (hm : Poly M) :
    Poly (fun i => price (x i) (K i) (M i) (N i) (R i)) := by
  have b := budget_poly h
  have table : Poly (fun i => tableSize (budget (x i) (N i))) :=
    (Poly.const _).add ((Poly.const 3).mul
      ((((b.add (Poly.const 1)).mul (Poly.const 9)).mul (Poly.const _)).add (Poly.const _)))
  exact AddressWire.Print.lookup_poly hk hm
    ((Poly.const 23).add ((Poly.const 2).mul (Param.poly h .port)))
    table (LengthMeter.clock_poly h.users.index b b hr) hr

theorem both_poly (h : Stable N x) (hr : Poly R) :
    (Poly fun i => price (x i) (keyBits (x i).p) (rowBits (x i).p) (N i) (R i)) ∧
      Poly fun i => price (x i) (bits (x i).p) ((x i).p.secBytes*8) (N i) (R i) := by
  have ports : Poly fun i => portWidth (x i).p := Param.poly h .port
  have keys : Poly fun i => keyBits (x i).p := (Poly.const 1).add (h.seed.add h.seed)
  have rows : Poly fun i => rowBits (x i).p := ports.of_le (by intro i; unfold portWidth; omega)
  exact ⟨price_poly h hr keys rows,price_poly h hr (Param.poly h .hash) (Param.poly h .field)⟩

end Growth
end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
