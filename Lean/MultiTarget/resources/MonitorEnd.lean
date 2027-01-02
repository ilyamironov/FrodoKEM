import MonitorBudget
import MonitorLive
import MonitorRefines

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Physical
open QuantumDecapInstrument.Sequence
open Coherent (source_fits source_within inner_within passes)
open Coherent.Synth (norm_input plan_parts)
open private basis_of_run from SynthBasis
open AddressWire.Factory (Block)
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (b : Engine a sz)
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "cap" => caps j
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j cap z h T
local notation "Z" => Physical.emptyEntry p W
local notation "E" => Detector.layout a sz j z h T
local notation "L" => image a sz b j z
local notation "d" => placeWidth a sz j
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))
local notation "bound" => 2*(Q+Q)
open GHS5
local notation "driver" => printers a sz b
local notation "raw" => AddressWire.Budget.output driver j z

local notation "wg" => placeWidth_gen a sz
local notation "probeCount" => UniformGate.probes a
local notation "rounds" => fun i => 2^logWindow (UniformGate.probes a i)

/-- A single implementation of the instruction once it has been selected.
It must have both an ideal-tape and a seeded implementation at precisely
the same gate addresses. -/
structure ExecutesBody : Prop where
  ideal : ∀ i pkt privateTable table,
    Body a sz b i pkt privateTable table AddressWire.run
  seeded : ∀ i pkt {r} (coin : Coins p r) table,
    Body a sz b i pkt (PrivateCoins.eval coin) table (AddressWire.seeded coin)

theorem ExecutesBody.correct (k : ExecutesBody a sz b) :
    Correct a sz b j :=
  fun pkt ht table => columns_of_body a sz b j pkt ht table (logical ht table d)
    (fun _ _ => rfl) (k.ideal j pkt ht table)

variable {r : ℕ} (c : Coins p r)
local notation "ht" => PrivateCoins.eval c
local notation "joint" => Routed.Joint.programs a j cap z ht T

theorem ExecutesBody.physical_basis (k : ExecutesBody a sz b) (base : Ietf.Primitives) :
    BasisParts (Detector.layout a sz j z ht T) ht T z.1.candidate
      (Control.compile (joint).tree (source_fits a j cap z ht T base) v₀ (norm_input p W) Z).plan
      (AddressWire.decoded (w:=d) (AddressWire.seeded c) raw) :=
  seeded_basis a sz b j z T c base (columns_of_body a sz b j z _ T (physical c T d)
    (fun regs inv => Select.seeded a sz j z regs T c inv) (k.seeded j z c T))

/-- When no ticks are scheduled the instruction circuit is unreachable.
This specialization requires no input gate printer, including for the
physical terminal detector. -/
def noTicks : Engine a sz := ⟨fun _ _ => [],Routine.Streaming.Script.fixed []⟩

theorem empty_family {Y : Type} (base : Y → Ietf.Primitives) (clockZero : ∀ i, a.uniform.time i = 0) :
    let m := noTicks a sz
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz m i)) ∧
    (Poly (time a sz m (fun _ => 0)) ∧ Poly (space a sz m (fun _ => 0))) ∧
    (Poly (time a sz m rounds) ∧ Poly (space a sz m rounds)) :=
  ⟨fun i => zero_corresponds a sz (noTicks a sz) i base (clockZero i), (overheads a sz (noTicks a sz)).2⟩

theorem verified {Y : Type} (base : Y → Ietf.Primitives) (k : ExecutesBody a sz b) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz b i)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time a sz b (fun _ => 0)) ∧ Poly (space a sz b (fun _ => 0))) ∧
    (Poly (time a sz b rounds) ∧ Poly (space a sz b rounds)) :=
  ⟨fun i => corresponds a sz b i base (k.correct a sz b i),overheads a sz b⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
