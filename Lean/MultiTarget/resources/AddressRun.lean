import AddressBudget
import AddressCompact
import SynthTransport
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
set_option maxHeartbeats 210000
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
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Wired
open AddressWire
open Compact (placeWidth indicator register)

variable (plan : ∀ i pkt, Plan a sz i pkt)
    (m : Printers a sz plan)

local notation "w₀" => placeWidth a sz j
local notation "raw" => Budget.output m j z
local notation "script" => decoded (w:=w₀) (p:=p) AddressWire.run raw

/-- Pointwise equality of the physical, coefficient-based implementation
and the full adaptive evaluator. No conditioning on the input state of
a bus, nor an extra disjointness assertion about a sampled hash. -/
theorem seeded_output {r : ℕ} (coin : Coins p r) (T : Table p) (mode : Public.Mode) :
    (((decoded (w:=w₀) (seeded coin) raw).compile (Q+Q)).atTape (PrivateCoins.eval coin)).output T mode =
      (((executable a j cap z).compile (Q+Q)).atTape (PrivateCoins.eval coin)).output T mode := by
  have e : raw = Binary.emit (listing a sz plan j z) := (m.uniform.withClock.1.generates j z).2
  rw [e,listing,← Slim.run_eq a sz j z]
  exact (seeded_transport a sz j z (plan j z) coin T).output (injective a sz j z) (Q+Q) mode

theorem private_calls :
    ((script).compile (Q+Q)).program.calls ≤ 3*Budget.g m j := by
  have e : raw = Binary.emit (listing a sz plan j z) := (m.uniform.withClock.1.generates j z).2
  rw [e]
  exact (AddressWire.calls _ _).trans (Nat.mul_le_mul_left 3 (m.uniform.withClock.1.length j z))

variable (r : ℕ → ℕ)
def time := Budget.time m (Compact.placeWidth_gen a sz) (UniformGate.probes a) r
def space := Budget.space m (Compact.placeWidth_gen a sz) (UniformGate.probes a) r

/-- Uniform binary backend, conditional on the elementary implementations
and their five block printers. Correspondence concerns the parsed
extension of the alphabet. The original Schedule type is unchanged. -/
theorem preservation {X : Type} (base : X → Ietf.Primitives) (hr : Poly r) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz i plan m)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    Poly (time a sz plan m r) ∧ Poly (space a sz plan m r) :=
  ⟨fun i => corresponds a sz i plan m base,a.preservation sz.polynomial.1,
    Budget.polynomial m (Compact.placeWidth_gen a sz) (UniformGate.probes a) r
      sz (probes_poly a) hr⟩

end Wired
end
end Frodo.Security.SeedOnly.UniformGate.Free
