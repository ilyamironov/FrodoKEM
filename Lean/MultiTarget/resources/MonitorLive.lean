import MonitorBoardReady
import MonitorState
import MonitorLens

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


variable (r : List ℕ)
local notation "go" => Select.routed a sz j z r false
local notation "back" => Select.routed a sz j z r true
local notation "phase₀" => PublicGen.Selector.phaseAt r
local notation "index₀" => Routine.Streaming.atReg 0 r
local notation "slot" => loaded a sz j z h T phase₀ index₀

theorem pair (y : Label p W (R).height) :
    Moves (gate h T (AddressWire.run go)) ((E).label y) (slot y) ∧
    Moves (gate h T (AddressWire.run back)) (slot y) ((E).label y) := by
  rw [focus_eq]
  exact Select.perform a sz j z r h T (focus a j z h T y)

theorem undo (v : State (Label p W (R).height)) :
    gate h T (AddressWire.run back) (sumState slot v) = (E).pack v := by
  rw [expansion,sumState,sumState,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul]
  exact congrArg (v y • ·) (pair a sz j z h T r y).2.column

/-- An isolated instruction on a loaded state. No traversal, selector
unitary, probe, parser, or amplification appears in the spec. -/
def Body (f : AddressWire.Mode p d) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ y : Label p W (R).height,
    Control.Structural.live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i y →
    gate h T (f (b.code j z)) (Loader.vector (loaded a sz j z h T A i y)) =
      sumState (loaded a sz j z h T A i)
        ((Control.Structural.tick (R).tree (R).height A i).eval Z (EuclideanSpace.single y 1))

theorem columns_of_body {f : AddressWire.Mode p d} (ev : Executes h T f)
    (same : ∀ regs inv, gate h T (f (Select.routed a sz j z regs inv)) =
        gate h T (AddressWire.run (Select.routed a sz j z regs inv)))
    (ok : Body a sz b j z h T f) : TickColumns a sz b j z h T f := by
  intro mode pos A e ha i hi y hy
  let args := [i,pos,mode]
  have pick : PublicGen.Selector.phaseAt args = A := e
  have atIndex : Routine.Streaming.atReg 0 args = i := rfl
  have step := (pair a sz j z h T args y).1.column
  have rev := undo a sz j z h T args
  rw [pick,atIndex] at step rev
  have programs : (L).step mode pos i =
      Select.routed a sz j z args false ++ b.code j z ++ Select.routed a sz j z args true := rfl
  rw [programs,ev.append,ev.append,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,same args false,same args true,packed_single]
  unfold prepared at step
  rw [step]
  rw [ok A ha i hi y hy]
  exact rev _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
