import MonitorOracleFast

/-! Uniform finite machines for the two placed fragments. The explicit
budget bounds their states and time together. It therefore also bounds
every intermediate configuration, including all bits printed so far. -/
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
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n m w : ℕ}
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

namespace Start
open UniformCircuit.Routine.Streaming
open AddressWire.Print (meter meter_append meter_congr replyFee loop_poly)
open MatrixOracle.Demand.Binary (stride)

variable {x : ℕ → PublicGen.Input} {N R K : ℕ → ℕ}

theorem chunk_poly (h : Stable N x) (hr : Poly R) (hk : Poly K) (e : ℕ → Expr)
    (he : Poly fun i => (e i).price (x i) (N i)) :
    Poly (fun i => chunkPrice (x i) (e i) (K i) (N i) (R i)) := by
  have b := he.add ((Poly.const 2).mul (hk.add (Poly.const 1)))
  have table : Poly (fun i => tableSize ((e i).price (x i) (N i) + 2*(K i+1))) :=
    (Poly.const _).add ((Poly.const 3).mul
      ((((b.add (Poly.const 1)).mul (Poly.const 9)).mul (Poly.const _)).add (Poly.const _)))
  have a : Poly (fun i => stride (x i).p) :=
    (Poly.const 23).add ((Poly.const 2).mul (Param.poly h .port))
  have k := LengthMeter.clock_poly h.users.index b b hr
  have fee := ((Poly.const 2).mul (loop_poly table k hr (a.add (Poly.const 1)))).add
    (((Poly.const 12).mul a).add (Poly.const 14))
  exact (hk.mul fee).add (Poly.const 2)

theorem mask_poly (h : Stable N x) (hr : Poly R) :
    Poly fun i => maskPrice (x i) (N i) (R i) := by
  have t : Poly (fun i => portWidth (x i).p) := Param.poly h .port
  have r : Poly (fun i => rowBits (x i).p) :=
    t.of_le (by intro i; unfold portWidth; omega)
  have m : Poly (fun i => bits (x i).p + (x i).p.secBytes*8) :=
    (Param.poly h .hash).add (Param.poly h .field)
  have n : Poly (fun i => keyBits (x i).p + rowBits (x i).p) :=
    t.of_le (by intro i; unfold portWidth; omega)
  have literal := MatrixOracle.Packed.Diagonal.constant (N:=N) (R:=fun _ => 0) 0 r
  have extra := MatrixOracle.Packed.Diagonal.constant (N:=N) (R:=fun _ => 0) 0
    (t.add (Poly.const 3))
  have tail : Poly (fun i => (tailPort (x i).p).price (x i) (N i)) :=
    (((((publicStart.price_poly h).add (((publicKey.price_poly h).add literal).add
      (Expr.slots.price_poly h))).add ((1+Expr.addr).price_poly h)).add
        (Expr.payload.price_poly h)).add literal).add extra
  have field (e : Expr) := chunk_poly h hr m (fun _ => e) (e.price_poly h)
  exact (chunk_poly h hr t (fun _ => 0) (Expr.price_poly h 0)).add
    (((field firstPort).add (field secondPort)).add ((field privateStart).add
      ((chunk_poly h hr n (fun _ => publicStart) (publicStart.price_poly h)).add
        (chunk_poly h hr t (fun i => tailPort (x i).p) tail))))

end Start

open AddressWire.Print (meter meter_append meter_congr)

def scanMachine : Uniform In (fun i v => encode (scanFragment a sz i v).code) :=
  (placedScanPrint a sz 0 (Start.fast a sz 0)).uniform

def directMachine : Uniform In (fun i v => encode (directFragment a sz i v).code) :=
  (placedDirectPrint a sz 0 (Start.fast a sz 0)).uniform

def scanBudget (x : PublicGen.Input) (i : ℕ) :=
  price x (keyBits x.p) (rowBits x.p) i 0 + 2*Start.maskPrice x i 0

def directBudget (x : PublicGen.Input) (i : ℕ) :=
  price x (bits x.p) (x.p.secBytes*8) i 0 + 2*Start.maskPrice x i 0

theorem machine_costs :
    (scanMachine a sz).machine.states + (scanMachine a sz).time j ≤ scanBudget X j ∧
    (directMachine a sz).machine.states + (directMachine a sz).time j ≤ directBudget X j := by
  have m := Start.fast_bound a sz 0 j 0
  have h := scan_price a sz 0 j 0
  have l := direct_price a sz 0 j 0
  constructor
  · change meter (placedScanPrint a sz 0 (Start.fast a sz 0)) j 0 ≤ _
    rw [placedScanPrint,meter_congr,meter_append,meter_append]
    exact (Nat.add_le_add (Nat.add_le_add m h) m).trans_eq (by
      change _ = price X (keyBits p) (rowBits p) j 0 + 2*Start.maskPrice X j 0
      omega)
  · change meter (placedDirectPrint a sz 0 (Start.fast a sz 0)) j 0 ≤ _
    rw [placedDirectPrint,meter_congr,meter_append,meter_append]
    exact (Nat.add_le_add (Nat.add_le_add m l) m).trans_eq (by
      change _ = price X (bits p) (p.secBytes*8) j 0 + 2*Start.maskPrice X j 0
      omega)

def spaceBudget (i input k : ℕ) :=
  (k+1) + 3*(i+input+3+2*k) + (symbolWidth Bool+1)*k

def packetLength (p : Profile) (u c : ℕ) := inputSize p u c + u*(p.n*(p.n*p.d))

def Printed {out : ∀ i, Packet p (users i) (caps i) → List Bool}
    (u : Uniform In out) (t : ℕ) :=
  (u.machine.run j (In j z) (u.time j)).output = out j z ∧
  u.time j ≤ t ∧
  ∀ k ≤ u.time j, (u.machine.run j (In j z) k).space ≤
    spaceBudget j (packetLength p (users j) (caps j)) t

theorem printed {out : ∀ i, Packet p (users i) (caps i) → List Bool}
    (u : Uniform In out) (t : ℕ) (h : u.machine.states + u.time j ≤ t) :
    Printed j z u t := by
  have ht : u.time j ≤ t := (Nat.le_add_left _ _).trans h
  have hs : u.machine.states ≤ t := (Nat.le_add_right _ _).trans h
  refine ⟨(u.generates j z).2,ht,?_⟩
  intro k hk
  have hi : (In j z).length ≤ packetLength p (users j) (caps j) := (serial_exact true z).le
  refine (u.space_bound j z hi hk).trans ?_
  unfold Uniform.space Machine.space spaceBudget
  gcongr

theorem exact_prints :
    Printed j z (scanMachine a sz) (scanBudget X j) ∧
    Printed j z (directMachine a sz) (directBudget X j) :=
  ⟨printed j z _ _ (machine_costs a sz j).1,printed j z _ _ (machine_costs a sz j).2⟩

theorem space_poly {N L K : ℕ → ℕ} (hn : Poly N) (hl : Poly L) (hk : Poly K) :
    Poly fun i => spaceBudget (N i) (L i) (K i) :=
  (((hk.add (Poly.const 1)).add ((Poly.const 3).mul
    (((hn.add hl).add (Poly.const 3)).add ((Poly.const 2).mul hk)))).add
      ((Poly.const (symbolWidth Bool+1)).mul hk))

theorem machine_poly {x : ℕ → PublicGen.Input} {N L : ℕ → ℕ} (h : Stable N x) (hl : Poly L) :
    (Poly fun i => scanBudget (x i) (N i)) ∧
    (Poly fun i => directBudget (x i) (N i)) ∧
    (Poly fun i => spaceBudget (N i) (L i) (scanBudget (x i) (N i))) ∧
    (Poly fun i => spaceBudget (N i) (L i) (directBudget (x i) (N i))) := by
  have m := (Poly.const 2).mul (Start.mask_poly h (Poly.const 0))
  obtain ⟨c,d⟩ := both_poly h (Poly.const 0)
  exact ⟨c.add m,d.add m,space_poly h.users.index hl (c.add m),space_poly h.users.index hl (d.add m)⟩

theorem fixed_poly :
    (Poly (scanBudget X)) ∧ (Poly (directBudget X)) ∧
    (Poly fun i => spaceBudget i (packetLength p (users i) (caps i)) (scanBudget X i)) ∧
    (Poly fun i => spaceBudget i (packetLength p (users i) (caps i)) (directBudget X i)) :=
  machine_poly (fixed_input X)
    ((inputSize_poly p sz.polynomial.1 sz.polynomial.2).add (sz.polynomial.1.mul (Poly.const _)))

end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
