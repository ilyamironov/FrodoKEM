import ReserveBody
import MonitorKernelBridge

/-! Translate both directions of the selector and all its port transfers
with the same physical offset as the body. The live column contract is
necessary and sufficient for this complete elementary tick. -/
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


def layout := Extend.lift (pad_inj a sz j) E
local notation "L" => layout a sz j z h T
local notation "slot" => loaded a sz j z h T
local notation "shift₀" => Route.lift a sz j
local notation "sel" => Select.routed a sz j z

def step (xs : Block p D₁) (r : List ℕ) : Block p D₁ :=
  shift₀ (sel r false) ++ xs ++ shift₀ (sel r true)

def image (xs : Block p D₁) : AddressWire.Factory.Image p D₁ where
  clock := Q
  signal := boardAt (dataBits p U) (pool p U) (indicator a sz j)
  init := shift₀ (Routing.init a sz j)
  step mode probe i := step a sz j z xs [i,probe,mode]
  detect idx := shift₀ (Detector.code a sz j z idx)

variable (xs : Block p (Route.width a sz j)) (f : AddressWire.Mode p (Route.width a sz j))

def Columns : Prop :=
  ∀ mode pos (A : Pass), PublicGen.Selector.phaseAt [0,pos,mode] = A →
    Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    gate h T (f ((image a sz j z xs).step mode pos i)) ((L).pack (EuclideanSpace.single x 1)) =
      (L).pack ((tick₀ A i).eval Z (EuclideanSpace.single x 1))

def Installed : Prop :=
  ∀ r inv, Along e (gate h T (AddressWire.run (sel r inv)))
    (gate h T (f (shift₀ (sel r inv))))

variable {f}
theorem installed (ok : Installed a sz j z h T f) (r : List ℕ) (y : actual) :
    let x := (L).label y
    let w := load₀ (PublicGen.Selector.phaseAt r) (Routine.Streaming.atReg 0 r) y
    Moves (gate h T (f (shift₀ (sel r false)))) x w ∧
    Moves (gate h T (f (shift₀ (sel r true)))) w x := by
  have effect := Machine.pair a sz j z h T r y
  exact ⟨effect.1.along (ok r false),effect.2.along (ok r true)⟩

theorem remove (ok : Installed a sz j z h T f) (r : List ℕ) (v : State actual) :
    gate h T (f (shift₀ (sel r true)))
      (sumState (load₀ (PublicGen.Selector.phaseAt r) (Routine.Streaming.atReg 0 r)) v) =
      (L).pack v := by
  rw [expansion,sumState,sumState,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul]
  exact congrArg (v y • ·) (installed a sz j z h T ok r y).2.column

open private Machine.phase_code from MonitorKernelBridge
theorem body_iff_columns (exec : Executes h T f) (ok : Installed a sz j z h T f) :
    Join.Body a sz j z h T (gate h T (f xs)) ↔ Columns a sz j z h T xs f := by
  have one (mode pos : ℕ) (A : Pass) (pick : PublicGen.Selector.phaseAt [0,pos,mode] = A)
      (i : ℕ) (y : actual) :
      gate h T (f ((image a sz j z xs).step mode pos i)) ((L).pack (EuclideanSpace.single y 1)) =
        (L).pack ((tick₀ A i).eval Z (EuclideanSpace.single y 1)) ↔
      gate h T (f xs) (Loader.vector (load₀ A i y)) =
        sumState (load₀ A i) ((tick₀ A i).eval Z (EuclideanSpace.single y 1)) := by
    let args := [i,pos,mode]
    have phase : PublicGen.Selector.phaseAt args = A := pick
    have idx : Routine.Streaming.atReg 0 args = i := rfl
    have start := (installed a sz j z h T ok args y).1.column
    have back := remove a sz j z h T ok args
    rw [phase,idx] at start back
    unfold prepared Loader.vector at start
    change gate h T (f (step a sz j z xs args)) _ = _ ↔ _
    rw [step,exec.append,exec.append,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply,packed_single,start,← back]
    exact (gate h T (f (shift₀ (sel args true)))).injective.eq_iff
  constructor
  · intro body mode pos A pick ha i hi y hy
    exact (one mode pos A pick i y).mpr (body A ha i hi y hy)
  · intro cols A ha i hi y hy
    obtain ⟨mode,pos,pick⟩ := Machine.phase_code ha
    exact (one mode pos A pick i y).mp (cols mode pos A pick ha i hi y hy)

theorem logical_iff :
    Join.Body a sz j z h T (gate h T (AddressWire.run xs)) ↔
      Columns a sz j z h T xs AddressWire.run :=
  body_iff_columns a sz j z h T xs (Machine.logical h T _) (fun r inv =>
    lift_logical a sz j (sel r inv) h T)

theorem seeded_iff {t : ℕ} (coin : Coins p t) :
    Join.Body a sz j z (PrivateCoins.eval coin) T ((AddressWire.compile coin xs).run T) ↔
      Columns a sz j z (PrivateCoins.eval coin) T xs (AddressWire.seeded coin) := by
  apply body_iff_columns a sz j z _ T xs (Machine.physical coin T _)
  intro r inv
  rw [← Select.seeded a sz j z r T coin inv]
  exact lift_seeded a sz j (sel r inv) coin T

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
