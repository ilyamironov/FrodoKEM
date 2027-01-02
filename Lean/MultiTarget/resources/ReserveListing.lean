import ReserveBasis

/-! When a body is an elementary list, parse the assembled five-block
schedule on the enlarged register and recover the complete basis theorem. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Control.Structural Physical Physical.HeaderGate
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open AddressWire.Install (Moves)
open AddressWire.Factory (Block)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option pp.maxSteps 430
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open QuantumDecapInstrument.Sequence
open Coherent (source_fits source_within inner_within)
open Coherent.Synth (norm_input plan_parts)
open private basis_of_run from SynthBasis
variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "Z" => Physical.emptyEntry p W
local notation "E" => Detector.layout a sz j z h T
local notation "D" => placeWidth a sz j
local notation "D₁" => Route.width a sz j
local notation "e" => Route.pad a sz j
local notation "base₀" => (fun y => e (Layout.label E y))
local notation "load₀" => (fun A i y => e (loaded a sz j z h T A i y))
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "reg" => AddressWire.Space p (D₁+1)
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))
attribute [local irreducible] placeWidth Route.pool

local notation "L" => layout a sz j z h T
local notation "slot" => loaded a sz j z h T
local notation "shift₀" => Route.lift a sz j
local notation "sel" => Select.routed a sz j z

local notation "cap" => caps j
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))
local notation "bound" => 2*(Q+Q)
local notation "zero₀" => (AddressWire.empty p,initial p (D₁+1))
local notation "lamp" => AddressWire.signal p (boardAt (dataBits p U) (pool p U) (indicator a sz j))
local notation "init₀" => shift₀ (Routing.init a sz j)
local notation "det" => fun idx => shift₀ (Detector.code a sz j z idx)
variable (f : AddressWire.Mode p (Route.width a sz j))

variable (xs : Block p (Route.width a sz j))
local notation "board" => image a sz j z xs
local notation "ph" => pass a sz j z f (f xs)

theorem phase_eq (ev : Executes h T f) (mode pos : ℕ) :
    gate h T (f ((board).phase mode pos)) = gate h T (ph mode pos) := by
  rw [AddressWire.Factory.Image.phase,AddressWire.Factory.sweep,ev.series,
    pass,cascade_eq]
  apply congrArg (fun fn => Control.Structural.chain fn (4*Q))
  funext i
  change gate h T (f (step a sz j z xs [i,pos,mode])) = _
  rw [step,ev.append,ev.append]
  rfl

theorem decoded_basis (base : Ietf.Primitives) (ev : Executes h T f)
    (kit : Surrounds a sz j z h T f)
    (ok : Join.Body a sz j z h T (gate h T (f xs))) :
    BasisParts L h T z.1.candidate
      (Control.compile (R).tree (source_fits a j cap z h T base) v₀ (norm_input p W) Z).plan
      (AddressWire.decoded f (AddressWire.Binary.emit (board).listing)) := by
  rw [AddressWire.decoded_emit]
  let cells (i : Fin (Q+Q)) : Assembly.Cell p reg :=
    ⟨f ((board).phase 1 i.val),f ((board).detect (some i.val)),
      f ((board).phase 2 i.val),lamp⟩
  have one (mode pos : ℕ) (A : Pass) (pick : PublicGen.Selector.phaseAt [0,pos,mode] = A)
      (ha : Routed.Ready (Q+Q) A) :
      BasisGate L (Control.Structural.play Z (R).tree (R).height A (4*Q))
        (gate h T (f ((board).phase mode pos))) := by
    rw [phase_eq a sz j z h T f xs ev]
    exact phase_ok a sz j z h T f _ kit.installed ok mode pos A pick ha
  refine plan_parts z.1.candidate (R).tree (source_fits a j cap z h T base)
    (source_within a j cap z h T) v₀ (norm_input p W) Z L h T _ cells ?_ ?_ ?_ ?_ ?_ ?_
  · change List.map _ (List.ofFn _) = _
    rw [List.map_ofFn]
    rfl
  · change prepared (gate h T (f (init₀ ++ (board).phase 0 0))) _ = _
    rw [ev.append,phase_eq a sz j z h T f xs ev]
    exact (congrArg (gate h T (ph 0 0)) kit.start).trans
      (pass_ok a sz j z h T f _ kit.installed ok 0 0 .boot rfl (Or.inl rfl) _
        (live_mono (SparseDB.blank_within Z (inner_within p W) (R).height) (Nat.zero_le _)))
  · exact fun i => one 1 i.val _ rfl (.inr ⟨i,.inl rfl⟩)
  · exact fun i => one 2 i.val _ rfl (.inr ⟨i,.inr rfl⟩)
  · exact fun i => kit.tests (some i.val)
  · exact kit.tests none

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
