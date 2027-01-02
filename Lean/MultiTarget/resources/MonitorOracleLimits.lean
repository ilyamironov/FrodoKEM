import MonitorOraclePoly
import AddressParseCostBound
import AddressWire
import PublicGenCost

/-! Fragment-level certificates including the binary parser, state and
workspace of the printer, switch gates, finite coins, and the physical
charge of each instruction. The bound holds for every packet. -/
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
variable {p : Profile} {w : ℕ}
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

namespace Limits
open AddressWire.Binary
open MatrixOracle.Demand.Binary (price_le stride)

theorem parse_cost (xs : List (AddressWire.Instr p (w+1))) (g : ℕ)
    (h : (encode xs).length ≤ g) :
    let b := Paid.bill p w g (encode xs).length (Paid.count xs)
    b.time ≤ Paid.time p w g ∧ b.space ≤ Paid.space p w g := by
  have ht : Paid.count xs * stride p ≤ g+1 := ((Paid.count_le xs).trans h).trans (Nat.le_succ _)
  have hn := (Nat.le_mul_of_pos_right (Paid.count xs)
    (show 0 < stride p by unfold stride; omega)).trans ht
  have hc : Paid.count xs * Demand.Binary.price p w g ≤ (g+1)*(4*slot p w g) := by
    refine (Nat.mul_le_mul_left _ (price_le p w g)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  dsimp only [Paid.bill,Paid.time,Paid.space]
  constructor
  · refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)) hc).trans ?_
    exact le_of_eq (by ring)
  · refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1))
      (Nat.mul_le_mul_right _ hn)).trans ?_
    exact le_of_eq (by ring)

def scanRate (p : Profile) :=
  6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 + 2*(3*keyBits p+5*bits p)

def directRate (p : Profile) (t : ℕ) :=
  6*(p.secBytes*8) + 2*bits p + queryWork t (bits p) + 2*(3*keyBits p+5*bits p)

def time (x : PublicGen.Input) (i t g rate : ℕ) :=
  g + Paid.time x.p ((placementExpr x.p).eval x i) g + (seedBits t (bits x.p) + (rate+1))

def space (x : PublicGen.Input) (i t g : ℕ) :=
  let w := (placementExpr x.p).eval x i
  spaceBudget i (Loader.input x i) g + Paid.space x.p w g + AddressWire.space x.p (w+1) t

variable {xs : ∀ i, Packet p (users i) (caps i) → List (AddressWire.Instr p (placeWidth a sz i+1))}
    (pr : Uniform (PacketBits p users caps) (fun i v => encode (xs i v)))

def PaidRun (t g rate : ℕ) :=
  let raw := (pr.machine.run j (In j z) (pr.time j)).output
  let k := Paid.count (xs j z)
  let b := Paid.bill p (size j) g raw.length k
  Paid.loop p (size j) g g raw = some (xs j z,k) ∧
  pr.time j + b.time + (seedBits t (bits p) + AddressWire.bill t (xs j z)) ≤ time X j t g rate ∧
  ∀ s ≤ pr.time j, (pr.machine.run j (In j z) s).space + b.space +
    (Storage.bits (AddressWire.Space p (size j+1)) + (portWidth p+1) +
      Horner.scratch p (2*t) + seedBits t (bits p)) ≤ space X j t g

theorem paid {t g rate : ℕ} (hm : Printed j z pr g)
    (hr : AddressWire.charge t (xs j z) ≤ rate) :
    PaidRun a sz j z (xs:=xs) pr t g rate := by
  obtain ⟨eq,clock,ram⟩ := hm
  have len := (pr.length j z).trans clock
  obtain ⟨ht,hs⟩ := parse_cost (xs j z) g len
  unfold PaidRun
  rw [eq]
  exact ⟨Paid.loop_ok g (xs j z) g len,
    Nat.add_le_add (Nat.add_le_add clock ht)
      (Nat.add_le_add_left (Nat.add_le_add_right hr 1) _),
    fun s h => Nat.add_le_add (Nat.add_le_add (ram s h) hs) (AddressWire.charged (xs j z) t).2⟩

theorem both (t : ℕ) :
    PaidRun a sz j z (xs:=fun i v => (scanFragment a sz i v).code)
      (scanMachine a sz) t (scanBudget X j) (scanRate p) ∧
    PaidRun a sz j z (xs:=fun i v => (directFragment a sz i v).code)
      (directMachine a sz) t (directBudget X j) (directRate p t) := by
  obtain ⟨ms,md⟩ := exact_prints a sz j z
  obtain ⟨rs,rd⟩ := placed_cost a sz j z t
  exact ⟨paid a sz j z (xs:=fun i v => (scanFragment a sz i v).code) _ ms rs,
    paid a sz j z (xs:=fun i v => (directFragment a sz i v).code) _ md rd⟩

section
variable {N T G K : ℕ → ℕ} {x : ℕ → PublicGen.Input}

theorem polynomial (h : Stable N x) (ht : Poly T) (hg : Poly G) (hk : Poly K) :
    (Poly fun i => time (x i) (N i) (T i) (G i) (K i)) ∧
    (Poly fun i => space (x i) (N i) (T i) (G i)) := by
  have hw : Poly fun i => (placementExpr (x i).p).eval (x i) (N i) := (placement_good h).value
  have hp : Poly fun i => portWidth (x i).p := Param.poly h .port
  have hs := (finite_coins ht (Param.poly h .hash)).2
  exact ⟨(hg.add (Paid.time_poly hp hw hg)).add (hs.add (hk.add (Poly.const 1))),
    ((space_poly h.users.index (Loader.input_poly h) hg).add (Paid.space_poly hp hw hg)).add
      (AddressWire.polynomial hp (hw.add (Poly.const 1)) ht hg).2⟩

theorem both_poly (h : Stable N x) (ht : Poly T) :
    ((Poly fun i => time (x i) (N i) (T i) (scanBudget (x i) (N i)) (scanRate (x i).p)) ∧
      Poly fun i => space (x i) (N i) (T i) (scanBudget (x i) (N i))) ∧
    ((Poly fun i => time (x i) (N i) (T i) (directBudget (x i) (N i)) (directRate (x i).p (T i))) ∧
      Poly fun i => space (x i) (N i) (T i) (directBudget (x i) (N i))) := by
  have hp : Poly fun i => portWidth (x i).p := Param.poly h .port
  have row : Poly fun i => rowBits (x i).p := hp.of_le (by intro i;unfold portWidth;omega)
  have key : Poly fun i => keyBits (x i).p := hp.of_le (by intro i;unfold portWidth;omega)
  have hash := Param.poly h .hash
  have mask := (Poly.const 2).mul (((Poly.const 3).mul key).add ((Poly.const 5).mul hash))
  have sr := (((((Poly.const 6).mul row).add ((Poly.const 2).mul key)).add
    ((Poly.const 6).mul h.seed)).add (Poly.const 1)).add mask
  have dr := ((((Poly.const 6).mul (Param.poly h .field)).add ((Poly.const 2).mul hash)).add
    (finite_coins ht hash).1).add mask
  obtain ⟨gs,gd,_⟩ := machine_poly h (Loader.input_poly h)
  exact ⟨polynomial h ht gs sr,polynomial h ht gd dr⟩

end
end Limits
end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
