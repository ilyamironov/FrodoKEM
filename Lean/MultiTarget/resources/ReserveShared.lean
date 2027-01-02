import ReserveQueries

/-! Only the body queries the shared oracle. Neither of the two digest
passes nor the extra private read in a detector uses that oracle. -/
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

private theorem rows {u : ℕ} (keys : Fin u → Pub p) (w : ℕ) :
    (block (BitRecord.Reply.Digest.Rows.code keys w)).weighted 0 1 0 = 0 := by
  let price (op : Op p (BitRecord.Reply.Digest.Rows.slots p u+(w+1))) :=
    op.lower.weighted 0 1 0
  have eq (xs : List (Op p (BitRecord.Reply.Digest.Rows.slots p u+(w+1)))) :
      (block xs).weighted 0 1 0 = (xs.map price).sum := by
    induction xs with
    | nil => rfl
    | cons o xs ih => exact congrArg (price o + ·) ih
  rw [eq,BitRecord.Reply.Digest.Rows.charge keys w price 0 0 0
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl),show price .privateHash = 0 by rfl]
  simp

private theorem neutral {n : ℕ} (xs : List (Local (Header p) n)) :
    (block (xs.map Op.localGate)).weighted 0 1 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + (block (xs.map Op.localGate)).weighted 0 1 0 = 0
    rw [ih]

open WideRead WideRead.Board Hardware in
private theorem detector_zero {u c : ℕ} [NeZero u] (w q k : ℕ)
    (z : Packet p u c) (idx : Option ℕ) (ops : List (Source.Opcode p)) (limit : ops.length ≤ q) :
    (AddressWire.run (wired w q k z idx ops limit)).weighted 0 1 0 = 0 := by
  let d := finalLayout w q k z
  have zero : (AddressWire.run (AddressWire.Bridge.Raw.code (bus d))).weighted 0 1 0 = 0 := by
    rw [← AddressWire.queries (fun _ => 0 : Coins p 0)]
    exact (AddressWire.Bridge.countsH (bus d).addr (bus d).reply (fun _ => 0 : Coins p 0)).2
  rw [wired]
  erw [AddressWire.weighted_append,AddressWire.weighted_append,AddressWire.weighted_append,zero]
  simp only [AddressWire.legacy_run,Program.weighted_reserve]
  rw [prepareOps,Placement.cat_calls,Placement.cat_calls,ctrlOps,Packed.gates,trOps,
    prefixOps,suffixOps,neutral,neutral,neutral,neutral,loader,BitSparse.Project.onBank,
    Placement.weighted_lift,rows]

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
local notation "ph" => pass a sz j z AddressWire.run m

theorem detector_shared (idx : Option ℕ) :
    (AddressWire.run (det idx)).weighted 0 1 0 = 0 := by
  dsimp only
  rw [installed_weight,Detector.code,AddressWire.Install.weights]
  exact detector_zero _ _ _ _ _ _ _

local notation "s" => schedule a sz j z AddressWire.run m
theorem queries (t : ℕ) (h : Tape p) :
    (((s).compile t).program.lower h).queries =
      (1+8*Q)*(4*Q)*(m.lower h).queries := by
  let cost := 4*Q*m.weighted 0 1 0
  let c := cell a sz j z AddressWire.run m
  have each (i : Fin (Q+Q)) :
      Assembly.Cell.cost 0 1 0 (c i) = cost+2*(0)+cost := by
    simp only [Assembly.Cell.cost,c,cell,cost]
    rw [pass_weight a sz j z m,pass_weight a sz j z m,detector_shared a sz j z]
  have visits := Machine.uniform_sum _ _ each
  have start : (AddressWire.run init₀).weighted 0 1 0 = 0 := by
    rw [installed_weight]
    exact (Routing.init_cost a sz j).weight _ _
  rw [Shared.Circuit.queries,Shared.Circuit.queries,Program.weighted_lower,Program.weighted_lower,
    Assembly.Script.compile_cost]
  change (AddressWire.run init₀).weighted 0 1 0 + (ph 0 0).weighted 0 1 0 +
    2*(((List.ofFn c).map (Assembly.Cell.cost 0 1 0)).sum +
      (AddressWire.run (det none)).weighted 0 1 0) + _ * 0 = _
  rw [start,pass_weight,List.map_ofFn,detector_shared]
  simp only [Function.comp_def,visits]
  unfold cost
  ring

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
