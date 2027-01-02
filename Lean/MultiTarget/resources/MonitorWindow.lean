import MonitorFive
import SynthBasis
import MonitorRegister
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

def origin (y : Label p W (R).height) :=
  (register a sz j z (Detector.placed a j (caps:=caps) ((frame).label y))).2

def window (y : Label p W (R).height) : Register p N :=
  ((initial p N).1, (pt (origin a sz j z h T y)) ∘ addr₀)

theorem segments :
    portWidth p + N ≤ rp ∧ rp ≤ base₀ ∧ base₀ ≤ d := by
  have hh := (Routing.fits a sz j).copyRight
  change base₀ + count ≤ d at hh
  refine ⟨Nat.le_add_right _ _,?_,(Nat.le_add_right _ _).trans hh⟩
  let row := Expr.lit (rowBits p)
  let select := Expr.port+Expr.selector (2*Expr.q)
  let ports := Expr.u*Expr.out+3*(Expr.hash+Expr.out)
  let front := 1+(Expr.seed+Expr.seed)+row+Expr.slots
  have grow (a b c g l : ℕ) : a+(b+(c+g)) ≤ a+(b+(c+(g+l))) := by omega
  exact (grow (select.eval X j) (ports.eval X j) (front.eval X j) ((1+Expr.addr).eval X j)
    ((Expr.payload+(row+(Expr.port+(Expr.port+3)))).eval X j)).trans (Nat.le_add_right _ _)

theorem position (i : Fin N) :
    addr₀ i = PublicGen.Traces.wire d (portWidth p+i.val) := by
  obtain ⟨l,m,r⟩ := segments a sz j
  apply Fin.ext
  have lt := (Nat.add_lt_add_left i.isLt (portWidth p)).trans_le (l.trans (m.trans r))
  exact (wire_val lt).symm

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
