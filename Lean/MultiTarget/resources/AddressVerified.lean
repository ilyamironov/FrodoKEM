import AddressEnvelope
import AddressCounters
import AddressRun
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

variable (plan : ∀ i pkt, Plan a sz i pkt) (b : Bodies a sz plan)
local notation "driver" => Bodies.printers a sz plan b
local notation "clock" => UniformGate.probes a
local notation "window" => fun i => 2^logWindow (UniformGate.probes a i)

/-- Both counters are derived. The remaining inputs are the synthesis
of each forward block and the uniform construction of those bodies.
The depth of the amplified run is allowed to reach the window size. -/
theorem verified {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz i plan driver)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time a sz plan driver (fun _ => 0)) ∧ Poly (space a sz plan driver (fun _ => 0))) ∧
    (Poly (time a sz plan driver window) ∧ Poly (space a sz plan driver window)) := by
  obtain ⟨h,s,t⟩ := preservation a sz plan driver (fun _ => 0) base (Poly.const 0)
  exact ⟨h,s,t,(preservation a sz plan driver window base (window_poly (probes_poly a))).2.2⟩

theorem bit_bounds (r : ℕ → ℕ) (M : ℕ)
    (h : AddressWire.Budget.Covers driver (Compact.placeWidth_gen a sz) clock r j M) :
    time a sz plan driver r j ≤ 6400*M^7 ∧ space a sz plan driver r j ≤ 900*M^5 :=
  AddressWire.Budget.bounds driver (Compact.placeWidth_gen a sz) clock r h

end Wired
end
end Frodo.Security.SeedOnly.UniformGate.Free
