import MonitorState
import MonitorRefines
import MonitorBudget
import MonitorBoardReady

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 335000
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
open AddressWire.Factory (Block)

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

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
open Physical.HeaderGate (Along)
local notation "address" => Wired.embed a sz j z
local notation "slot" => Detector.link a sz j z
local notation "work" => PrivateCoins.Program.reserve (Register p N) (Free.interpreter a j cap z)
local notation "ok" => BitRecord.Select.aligned p
local notation "src" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))

/-- A stronger, purely local sufficient condition. One circuit implements
the existing free interpreter. Both the proof and printer are independent
of the phase, position and number of visits. -/
structure Kernel where
  instruction : ∀ i (pkt : Packet p (users i) (caps i)), AddressWire.Fragment (Wired.embed a sz i pkt)
    ((Free.interpreter a i (caps i) pkt).reserve (Register p
      (Packed.Tick.Sweep.wires p (widths i) (users i) (caps i)
        (a.uniform.time i) (2*a.uniform.time i))))
  emit : Routine.Streaming.Script (MatrixOracle.Packed.PacketBits p users caps) 0
    (fun i pkt _ => AddressWire.Binary.encode (instruction i pkt).code)

variable (k : Kernel a sz)
def Kernel.engine : Engine a sz := ⟨fun i pkt => (k.instruction i pkt).code,k.emit⟩

variable {t : ℕ} (c : Coins p t)
local notation "ht" => PrivateCoins.eval c
local notation "joint" => Routed.Joint.programs a j cap z ht T

private theorem lift_column {I K V : Type} [Fintype I] [Fintype K] [Fintype V]
    {wt : I → ℕ} {n : ℕ} {e : K → V} (inj : Function.Injective e) (l : Layout wt n K)
    {A : Unitary K} {B : Unitary V} (sim : Along e A B)
    (x : I) (v : State I) (h : A (l.pack (EuclideanSpace.single x 1)) = l.pack v) :
    B ((Extend.lift inj l).pack (EuclideanSpace.single x 1)) = (Extend.lift inj l).pack v := by
  rw [packed_single] at h ⊢
  exact Extend.start inj l sim (l.label x) v h

local notation "central" => Coherent.Synth.body cx W Q k₀ ℓ le_rfl c z ok le_rfl
local notation "iss" => Coherent.Synth.paddedIssue cx ok a j cap z c k₀ ℓ le_rfl
local notation "innerLayout" => Extend.lift (Coherent.Synth.place_inj (p:=p) (u:=U) W Q k₀ ℓ)
  (Coherent.register cx a j cap z c T k₀ ℓ)

private theorem middle_ok {f : AddressWire.Mode p d}
    (ha : WidePort.answer c = WidePort.specification ht)
    (mid : Along address (gate ht T work) (gate ht T (f (b.code j z)))) :
    Along slot ((central).run T) (gate ht T (f (b.code j z))) := by
  have inner := Free.freeBody_ok cx W Q k₀ ℓ le_rfl z ok le_rfl c ht T rfl ha
  have ext := Free.extra_ok (Free.interpreter a j cap z) (initial p N) ht T
  -- Identify the two occurrences of the interpreter before composing the embeddings.
  dsimp only [Free.interpreter] at ext mid
  delta Detector.link
  have step := Free.chain inner ext
  have eq := Free.chain step mid
  dsimp only [Function.comp_def] at eq
  exact eq

private theorem issue_ok {f : AddressWire.Mode p d}
    (ex : Executes ht T f)
    (sel : ∀ r back, gate ht T (f (Select.routed a sz j z r back)) =
      gate ht T (AddressWire.run (Select.routed a sz j z r back)))
    (middle : Along slot ((central).run T) (gate ht T (f (b.code j z))))
    (mode pos : ℕ) (A : Pass) (ea : PublicGen.Selector.phaseAt [0,pos,mode] = A) (i : ℕ) :
    Along slot ((iss A i).run T) (gate ht T (f ((L).step mode pos i))) := by
  let r := [i,pos,mode]
  have pick : PublicGen.Selector.phaseAt r = A := ea
  have links := Select.along a sz j z r ht T
  have val : Routine.Streaming.atReg 0 r = i := rfl
  have opEq : a.code j z.1.keys = src := (a.generated j z.1.keys).2.symm
  rw [pick,val,opEq] at links
  have programs : (L).step mode pos i =
      Select.routed a sz j z r false ++ b.code j z ++ Select.routed a sz j z r true := rfl
  rw [programs,List.append_assoc,ex.append,ex.append,sel r false,sel r true]
  dsimp only [Coherent.Synth.paddedIssue, Coherent.Synth.indexed, Coherent.Synth.circuit,
    Shared.Circuit.run]
  have final := links.1.then_gate (middle.then_gate links.2)
  exact final

private theorem coin_ok {f : AddressWire.Mode p d}
    (run : ∀ mode pos (A : Pass), PublicGen.Selector.phaseAt [0,pos,mode] = A → ∀ i,
      Along slot ((iss A i).run T) (gate ht T (f ((L).step mode pos i)))) :
    TickColumns a sz b j z ht T f := by
  intro mode pos A ea ready i hi y live
  have col := Coherent.Synth.paddedColumn cx ok a j cap z c T k₀ ℓ le_rfl A i ready hi y live
  -- Name the output explicitly so unification need not reduce a full source tick.
  let next := ((Control.Structural.tick (joint).tree (joint).height A i).eval Z
    (EuclideanSpace.single y 1))
  dsimp only [Detector.layout]
  have step := run mode pos A ea i
  with_reducible_and_instances
    have lim := lift_column (Detector.link_inj a sz j z) innerLayout step y next col
    dsimp only [Coherent.register] at lim
    exact lim

/-- Selector correctness and the source proof discharge *all* tick
columns from one interpreter witness. The witnessing polynomial can
have a different degree from the one actually used for execution. -/
theorem ticks_of_interpreter {f : AddressWire.Mode p d}
    (ex : Executes h T f)
    (sel : ∀ r back, gate h T (f (Select.routed a sz j z r back)) =
      gate h T (AddressWire.run (Select.routed a sz j z r back)))
    (mid : Along address (gate h T work) (gate h T (f (b.code j z)))) :
    TickColumns a sz b j z h T f := by
  obtain ⟨t,coin,e,ha⟩ := PrivateCoins.realizes_all h
  subst h
  exact coin_ok a sz b j z T coin
    (issue_ok a sz b j z T coin ex sel (middle_ok a sz b j z T coin ha mid))

theorem Kernel.correct : Correct a sz (k.engine a sz) j :=
  fun pkt tape table => ticks_of_interpreter a sz (k.engine a sz) j pkt tape table
    (logical tape table d) (fun _ _ => rfl) ((k.instruction j pkt).logical tape table)

theorem Kernel.seeded :
    TickColumns a sz (k.engine a sz) j z ht T (AddressWire.seeded c) :=
  ticks_of_interpreter a sz (k.engine a sz) j z ht T (physical c T d)
    (fun r back => Select.seeded a sz j z r T c back) ((k.instruction j z).physical c T)

theorem Kernel.corresponds {P₀ : Type} (base : P₀ → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz (k.engine a sz) j) :=
  Machine.corresponds a sz (k.engine a sz) j base (k.correct a sz j)

theorem Kernel.basis (base : Ietf.Primitives) :
    BasisParts (Detector.layout a sz j z ht T) ht T z.1.candidate
      (Control.compile (joint).tree (source_fits a j cap z ht T base) v₀ (norm_input p W) Z).plan
      (AddressWire.decoded (w:=d) (AddressWire.seeded c)
        (AddressWire.Budget.output (printers a sz (k.engine a sz)) j z)) :=
  seeded_basis a sz (k.engine a sz) j z T c base (k.seeded a sz j z T c)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
