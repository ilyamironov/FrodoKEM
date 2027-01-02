import MonitorWindow
import MonitorFive
import SynthBasis
import MonitorBoardSlot
import MonitorTraceRouting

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
open PublicGen (ofFamily Expr)
open PublicGen.Traces (transfer_frame transfer_dst wire_val)
open AddressWire.Install (Moves)
open Hardware QuantumSparseStorage.Reversible Structural.Control StructPort.Route
local notation "X" => ofFamily a sz
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "H" => 2*Q*Physical.entryWidth p W
local notation "Y" => Packed.Tick.payloadWidth p W U (4*Q)
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "cx" => BitRecord.Select.direct p
local notation "frame" => BitSparse.frame cx W Q S (Routed.Joint.Run.fits R)
local notation "tab" => Wide.Common.layout cx W Q S ℓ (Routed.Joint.Run.fits R)
local notation "pt" => Routing.ports a sz j
local notation "reg" => AddressWire.Space p (d+1)
local notation "addr₀" => wire a sz j
local notation "count" => (Routing.records.eval X j)
local notation "lp" => Routing.left.eval X j
local notation "rp" => Expr.eval X (Routing.right p) j
local notation "base₀" => Expr.eval X (Routing.history p) j
local notation "code₀" => a.code j (Wire.PublicData.keys (Prod.fst z))
local notation "ops₀" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit₀" => a.uniform.length j (Wire.PublicData.keys (Prod.fst z))

variable (y : Label p (widths j) (Routed.Joint.programs a j (caps j) z h T).height)
local notation "F" => Coherent.Pins.Code p W U Q

/-- The state seen by the common selector, before loading an instruction. -/
def focus (x : Label p W (R).height) :=
  Coherent.Synth.place W Q k₀ ℓ (Coherent.clean F ((tab).label x))

theorem focus_eq :
    (E).label y = Detector.link a sz j z (focus a j z h T y) := by
  dsimp only [Detector.layout,Extend.lift,Function.comp_apply,focus]

variable (A : Pass) (i : ℕ)
def instruction (x : Label p W (R).height) : F → Bool :=
  Coherent.Pins.instruction W Q k₀ ℓ le_rfl z code₀ A i ((tab).label x)

theorem instruction_eq (ready : Routed.Ready (Q+Q) A) (hi : i < 4*Q) :
    instruction a j z h T A i y =
      Pulse.Payload.encode (4*Q) (Pulse.run (Stage.context z h T) W ops₀ A i
        (Source.Adaptive.Readout.tags (2*Q) (Stage.pad Z (R).height (2*Q) y))) := by
  unfold instruction
  rw [← (a.generated j z.1.keys).2]
  rw [← Coherent.Synth.padLayout cx W Q S ℓ (R).fits y]
  exact Coherent.Pins.reads cx W Q k₀ ℓ le_rfl T z ops₀ A i h ready hi
    (Stage.pad Z (R).height (2*Q) y)

/-- These bits are on the common register after the CNOT transfers
and selector, with routing already reversed. -/
def loaded (x : Label p W (R).height) :=
  Detector.link a sz j z (Select.updated a j z A i (focus a j z h T x))

theorem loaded_eq :
    loaded a sz j z h T A i y =
      Detector.link a sz j z (Select.toggle a j (caps:=caps) (focus a j z h T y)
        (instruction a j z h T A i y)) := by
  dsimp only [loaded,Select.updated,instruction,focus,Coherent.Synth.place,
    Coherent.Synth.cleared,Coherent.clean]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
