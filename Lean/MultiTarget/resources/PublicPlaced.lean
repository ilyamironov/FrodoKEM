import PublicRegister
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
set_option maxHeartbeats 530000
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

namespace Compact
abbrev Expander (a : Source.Family p users widths) (sz : Sizes users caps) :=
  ∀ i, Packet p (users i) (caps i) →
    Program p (SpaceAt a i (caps:=caps)) → List (Op p (placeWidth a sz i + 1))

variable (g : Expander a sz)

def placed : Driver a caps (placeWidth a sz) :=
  fun i pkt => ⟨register a sz i pkt,g i pkt,fun _ => indicator a sz i⟩

/-- No layout, measurement, width or clock assumptions. The remaining
semantic obligations concern just the leaves in the given assembly. -/
structure Implements : Prop where
  boot : Lower.Ready (register a sz j z) (g j z) (run a sz j z).boot
  cell : ∀ c ∈ (run a sz j z).cells,
    Lower.Ready (register a sz j z) (g j z) c.before ∧
    Lower.Ready (register a sz j z) (g j z) c.test ∧
    Lower.Ready (register a sz j z) (g j z) c.oracle
  decide : Lower.Ready (register a sz j z) (g j z) (run a sz j z).decide

private theorem valid_from_parts {w : ℕ} (s : Assembly.Script p I)
    (embed : I ↪ Register p (w+1)) (flag : Fin (w+1)) (f : Program p I → List (Op p (w+1)))
    (start : initial p (w+1) = embed s.initial)
    (boot : Lower.Ready embed f s.boot)
    (cell : ∀ c ∈ s.cells, Lower.Ready embed f c.before ∧
      Lower.Ready embed f c.test ∧ Lower.Ready embed f c.oracle)
    (decide : Lower.Ready embed f s.decide)
    (event : ∀ x, (embed x).2 flag = true ↔ x ∈ s.event)
    (probe : ∀ c ∈ s.cells, ∀ x, (embed x).2 flag = true ↔ x ∈ c.ready) :
    (Lower.Backend.mk embed f (fun _ => flag)).Valid s := by
  refine ⟨start,boot,?_,decide,event⟩
  intro c hc
  exact ⟨(cell c hc).1,(cell c hc).2.1,(cell c hc).2.2,probe c hc⟩

theorem placed_valid (h : Implements a sz j z g) :
    (placed a sz g j z).Valid (run a sz j z) :=
  valid_from_parts (run a sz j z) (register a sz j z) (indicator a sz j) (g j z)
    (register_start a sz j z) h.boot h.cell h.decide
    (register_event a sz j z) (register_probe a sz j z)

variable (impl : ∀ i pkt, Implements a sz i pkt g)
    (printer : Uniform (MatrixOracle.Packed.PacketBits p users caps)
      (tokens a sz (placeWidth a sz) (placed a sz g)))

def placedCertificate : Certificate a sz (placeWidth a sz) (placed a sz g) where
  leaves i pkt := placed_valid a sz i pkt g (impl i pkt)
  print := printer.withClock.1
  size := placeWidth_gen a sz
  clock := printer.withClock.2

abbrev placedSchedule :=
  schedule a sz _ _ (placedCertificate a sz g impl printer)

theorem placed_corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Corresponds a (placedSchedule a sz g impl printer) base j :=
  physical a sz j _ _ (placedCertificate a sz g impl printer) base

theorem placed_preservation {X : Type} (base : X → Ietf.Primitives) :
    let s := placedSchedule a sz g impl printer
    (∀ i, MatrixOracle.Corresponds a s base i) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (fun n => s.time n (UniformGate.probes a n) 0) ∧
      Poly (fun n => s.space n (UniformGate.probes a n) 0)) ∧
    (Poly (fun n => s.time n (UniformGate.probes a n) (logWindow (UniformGate.probes a n))) ∧
      Poly (fun n => s.space n (UniformGate.probes a n) (logWindow (UniformGate.probes a n)))) :=
  physical_preservation a sz _ _ (placedCertificate a sz g impl printer) base

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
