import JointPass
import JoinPrint
import UniformExecution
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
local notation "M" => middle a sz j z AddressWire.run
local notation "s" => Reserve.schedule a sz j z AddressWire.run M
local notation "count₀" => Q+Q

/-- An explicit mixed-model budget. The unit rate includes a charge for
the largest possible composed local layer. The two input allowances pay
for producing and retaining the local implementations and the surrounding
controller. The common packet, registered rows, coefficient basis,
setup counters and emitted query schedule have separate charges. -/
def rates (y x buildTime buildSpace : ℕ) : Simulation.Budget where
  users := U
  cap := caps j
  probes := 0
  shared := 0
  hashes := 0
  localOps := 0
  workspace := 0
  address := addressWidth p
  seed := 8*p.seedSEBytes
  field := bits p
  unit := localRate (portWidth p) + (prefixFixed p W Q + 37)*(y+1)
  access := 6*(8*p.seedSEBytes)+1+x
  frontTime := setupTime sz a j + AddressWire.Budget.prep p U (caps j) + clock a sz j + buildTime
  frontSpace := setupSpace sz a j + AddressWire.Budget.bank p U (caps j) +
    printSpace a sz j + buildSpace

def resources (y x bt bs : ℕ) : Simulation.Budget :=
  Assembly.budget (rates a sz j y x bt bs) (count₀) (blockSize a sz j) (registerCap a sz j)

variable (y x bt bs : ℕ)
local notation "b" => resources a sz j y x bt bs

theorem monitor_bound : Wire.BoundedMonitor b ((s).compile (count₀)) := by
  have size := (Flat.physical a sz j z 0).2.2.2
  exact (s).bounded (rates a sz j y x bt bs) (blockSize a sz j)
    (registerCap a sz j) List.length_ofFn (bounded_parts a sz j z) size

theorem run_bound (mode : Public.Mode) (i : Fin (Meter.draws mode))
    (c : Coins p ((b).length (Meter.draws mode))) :
    let mon := (s).compile (count₀)
    Wire.monitorTime b mon (Meter.draws mode) i c ≤ (b).time (Meter.draws mode) ∧
    Wire.monitorSpace b mon (Meter.draws mode) ≤ (b).space (Meter.draws mode) :=
  Wire.monitor_cost b _ (monitor_bound a sz j z y x bt bs) rfl mode i c

theorem run_poly {Y X BT BS L : ℕ → ℕ}
    (hy : Poly Y) (hx : Poly X) (ht : Poly BT) (hs : Poly BS) (hl : Poly L) :
    Poly (fun i => (resources a sz i (Y i) (X i) (BT i) (BS i)).time (L i)) ∧
    Poly (fun i => (resources a sz i (Y i) (X i) (BT i) (BS i)).space (L i)) := by
  obtain ⟨hu₀,hc₀⟩ := sz.polynomial
  have hi : Poly (fun i => AddressWire.Budget.input p (users i) (caps i)) :=
    (inputSize_poly p hu₀ hc₀).add (hu₀.mul (Poly.const _))
  have hd := drawBits_poly p hu₀ hc₀
  have pre : Poly (fun i => AddressWire.Budget.prep p (users i) (caps i)) :=
    (((hi.add (hu₀.mul hc₀)).add hd).add (Poly.const _)).add
      ((hu₀.mul (Poly.const _)).mul (Poly.const _))
  have data : Poly (fun i => AddressWire.Budget.bank p (users i) (caps i)) :=
    ((hi.add hd).add (Poly.const _)).add (Poly.const _)
  have zero := Poly.const 0
  have counters : Poly (setupTime sz a) :=
    ((sz.users.polynomial.add sz.caps.polynomial).add a.boundGen.polynomial).add
      (windowTicks_poly (probes_poly a))
  have aux : Poly (setupSpace sz a) :=
    (((sz.users.space_poly zero).add (sz.caps.space_poly zero)).add (a.boundGen.space_poly zero)).add
      (windowSpace_poly (probes_poly a))
  obtain ⟨_,clk,_,mem⟩ := print_poly a sz
  have hq := a.uniform.polynomial
  have fixed := prefix_poly p (UniformCircuit.Routine.Streaming.unary_poly a.widthGen) hq
  have pub : Assembly.PublicCosts (fun i => rates a sz i (Y i) (X i) (BT i) (BS i)) :=
    ⟨hu₀,hc₀,Poly.const _,Poly.const _,Poly.const _,
     (Poly.const _).add ((fixed.add (Poly.const 37)).mul (hy.add (Poly.const 1))),
     (Poly.const _).add hx,((counters.add pre).add clk).add ht,((aux.add data).add mem).add hs⟩
  have size := (Flat.uniform a sz zero).2.2.2.2.1
  exact quantum_preservation (Assembly.budget_regular pub (hq.add hq) (block_poly a sz) size) hl


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
