import ReserveStages

/-! Allow an arbitrary middle program on the larger register. The
startup, selectors and detector remain the translated physical lists. -/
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

variable (m : Program p (AddressWire.Space p (Route.width a sz j+1)))
local notation "enter" => fun r => f (shift₀ (sel r false))
local notation "leave" => fun r => f (shift₀ (sel r true))
local notation "test₀" => fun idx => f (det idx)

def dispatch (mode pos i : ℕ) : Program p reg :=
  let r := [i,pos,mode]
  .seq (.seq (enter r) m) (leave r)

def pass (mode pos : ℕ) : Program p reg :=
  Free.cascade (dispatch a sz j z f m mode pos) (4*Q)

local notation "ph" => pass a sz j z f m

def cell (i : Fin (Q+Q)) : Assembly.Cell p reg :=
  ⟨ph 1 i.val,test₀ (some i.val),ph 2 i.val,lamp⟩

def schedule : Assembly.Script p reg :=
  ⟨zero₀,.seq (f init₀) (ph 0 0),List.ofFn (cell a sz j z f m),test₀ none,lamp⟩

theorem dispatch_ok (kit : Installed a sz j z h T f)
    (ok : Join.Body a sz j z h T (gate h T m))
    (mode pos : ℕ) (A : Pass) (pick : PublicGen.Selector.phaseAt [0,pos,mode] = A)
    (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q) (y : actual) (hy : live₀ A i y) :
    gate h T (dispatch a sz j z f m mode pos i) ((L).pack (EuclideanSpace.single y 1)) =
      (L).pack ((tick₀ A i).eval Z (EuclideanSpace.single y 1)) := by
  let args := [i,pos,mode]
  have phase : PublicGen.Selector.phaseAt args = A := pick
  have idx : Routine.Streaming.atReg 0 args = i := rfl
  have start := (installed a sz j z h T kit args y).1.column
  have back := remove a sz j z h T kit args
  rw [phase,idx] at start back
  unfold prepared Loader.vector at start
  change gate h T (leave args) (gate h T m (gate h T (enter args)
    ((L).pack (EuclideanSpace.single y 1)))) = _
  rw [packed_single,start]
  exact (congrArg (gate h T (leave args)) (ok A ha i hi y hy)).trans (back _)

theorem cascade_eq {I : Type} [Fintype I] (xs : ℕ → Program p I) (n : ℕ) :
    gate h T (Free.cascade xs n) =
      Control.Structural.chain (fun i => gate h T (xs i)) n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Free.cascade,Control.Structural.chain]
    exact congrArg ((gate h T (xs 0)).trans ·) (ih (fun i => xs (i+1)))

theorem pass_ok (kit : Installed a sz j z h T f)
    (ok : Join.Body a sz j z h T (gate h T m))
    (mode pos : ℕ) (A : Pass) (pick : PublicGen.Selector.phaseAt [0,pos,mode] = A)
    (ha : Routed.Ready (Q+Q) A)
    (v : State actual) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    gate h T (ph mode pos) ((L).pack v) =
      (L).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v) := by
  rw [pass,cascade_eq]
  refine Coherent.passes L (fun i => (tick₀ A i).eval Z)
    (fun i => gate h T (dispatch a sz j z f m mode pos i)) (live₀ A) (4*Q) ?_ v ?_
  · intro i hi x hx
    exact ⟨dispatch_ok a sz j z h T f m kit ok mode pos A pick ha i hi x hx,
      tick_live _ Z _ _ _ A i (BitSparse.valid a j cap z h T) x hx⟩
  · intro x hx
    rw [Control.Structural.live]
    exact Nat.le_of_not_gt (fun g => hx (hv x g))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
