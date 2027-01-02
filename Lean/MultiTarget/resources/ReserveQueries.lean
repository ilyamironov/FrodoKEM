import ReserveSchedule
import MonitorQueries
import FreeScriptCost

/-! Exactly one private draw per detector evaluation in addition to
its two traversals of the users. Port transfers and selectors are free
of private lookups, independently of the supplied middle program. -/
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

open private Machine.uniform_sum from MonitorQueries

omit hu hc in
theorem installed_weight (xs : Block p D) (x y : ℕ) :
    (AddressWire.run (shift₀ xs)).weighted x y 0 = (AddressWire.run xs).weighted x y 0 :=
  AddressWire.Install.weights (Route.shift (dataBits p U) (pool p U) D) xs x y 0

theorem selector_weight (r : List ℕ) (inv : Bool) (x y : ℕ) :
    (AddressWire.run (shift₀ (sel r inv))).weighted x y 0 = 0 := by
  rw [installed_weight,Select.routed,AddressWire.weighted_append,
    AddressWire.weighted_append,Machine.selector_free,(Routing.enter_cost a sz j).weight,
    (Routing.leave_cost a sz j).weight]

local notation "ph" => pass a sz j z AddressWire.run m
theorem pass_weight (mode pos x y : ℕ) :
    (ph mode pos).weighted x y 0 = 4*Q*m.weighted x y 0 := by
  rw [pass,Free.cascade_weight _ _ _ _ _ (m.weighted x y 0),Nat.add_zero]
  intro i
  simp only [dispatch,Program.weighted]
  rw [selector_weight a sz j z,selector_weight a sz j z,Nat.zero_add,Nat.add_zero]

theorem detector_weight (idx : Option ℕ) :
    (AddressWire.run (det idx)).weighted 1 0 0 = 2*U+1 := by
  dsimp only
  rw [installed_weight,← Program.weighted_calls,Detector.calls]

local notation "s" => schedule a sz j z AddressWire.run m
theorem calls (t : ℕ) :
    ((s).compile t).program.calls =
      (1+8*Q)*(4*Q)*m.calls + (8*Q+2)*(2*U+1) := by
  let cost := 4*Q*m.weighted 1 0 0
  let c := cell a sz j z AddressWire.run m
  have each (i : Fin (Q+Q)) :
      Assembly.Cell.cost 1 0 0 (c i) = cost+2*(2*U+1)+cost := by
    simp only [Assembly.Cell.cost,c,cell,cost]
    rw [pass_weight a sz j z m,pass_weight a sz j z m,detector_weight a sz j z]
  have visits := Machine.uniform_sum _ _ each
  have start : (AddressWire.run init₀).weighted 1 0 0 = 0 := by
    rw [installed_weight]
    exact (Routing.init_cost a sz j).weight _ _
  rw [Program.weighted_calls,Assembly.Script.compile_cost,Program.weighted_calls]
  change (AddressWire.run init₀).weighted 1 0 0 + (ph 0 0).weighted 1 0 0 +
    2*(((List.ofFn c).map (Assembly.Cell.cost 1 0 0)).sum +
      (AddressWire.run (det none)).weighted 1 0 0) + _ * 0 = _
  rw [start,pass_weight,List.map_ofFn,detector_weight]
  simp only [Function.comp_def,visits]
  unfold cost
  ring

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
