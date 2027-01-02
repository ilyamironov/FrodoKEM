import ReserveTick

/-! Startup and all readouts operate on the extended register with
unchanged addresses for the header and oracle buses. -/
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

omit hu hc in
theorem blank :
    e (AddressWire.empty p,initial p (D+1)) = zero₀ := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  refine Fin.addCases (m:=dataBits p U+pool p U) (n:=D+1) ?_ ?_ i
  · intro b
    refine Fin.addCases (m:=dataBits p U) (n:=pool p U) ?_ ?_ b
    · intro t
      exact read_input _ (fun _ : Fin (dataBits p U) => false)
        (AddressWire.empty p,initial p (D+1)) t
    · intro t
      exact read_work _ (fun _ : Fin (dataBits p U) => false)
        (AddressWire.empty p,initial p (D+1)) le_rfl t
  · intro t
    exact read_board _ (fun _ : Fin (dataBits p U) => false)
      (AddressWire.empty p,initial p (D+1)) t

private theorem lamp_at {d : ℕ} (i : Fin (d+1)) (x : AddressWire.Space p (d+1)) :
    x ∈ AddressWire.signal p i ↔ x.2.2 i = true := by
  simp only [AddressWire.signal,Finset.mem_filter,Finset.mem_univ,true_and]

omit hu hc in
theorem signal (x : AddressWire.Space p (D+1)) :
    e x ∈ lamp ↔ x ∈ AddressWire.signal p (indicator a sz j) :=
  (lamp_at _ (e x)).trans ((iff_of_eq (congrArg (· = true)
    (read_board (pool p U) (fun _ : Fin (dataBits p U) => false) x (indicator a sz j)))).trans
    (lamp_at _ x).symm)

structure Surrounds : Prop where
  installed : Installed a sz j z h T f
  start : prepared (gate h T (f init₀)) zero₀ = (L).pack (Control.blank Z v₀ (R).height)
  tests : ∀ idx, BasisTest L (Control.Structural.event z.1.candidate (R).tree (R).height idx)
    (gate h T (f (det idx))) lamp

variable {f}
theorem surrounds {g : AddressWire.Mode p D}
    (ok : ∀ xs, Along e (gate h T (g xs)) (gate h T (f (shift₀ xs))))
    (same : ∀ r inv, gate h T (g (sel r inv)) = gate h T (AddressWire.run (sel r inv)))
    (start : Machine.Starts a sz j z h T g) (tests : Machine.Tests a sz j z h T g) :
    Surrounds a sz j z h T f where
  installed r inv := by rw [← same]; exact ok _
  start := by
    rw [← blank a sz j]
    exact Extend.start (pad_inj a sz j) E (ok _) _ _ start
  tests idx := Extend.test (pad_inj a sz j) E (ok _) _ _ _ (signal a sz j) (tests idx)

theorem logical_surrounds (base : Ietf.Primitives) :
    Surrounds a sz j z h T AddressWire.run :=
  surrounds a sz j z h T (g:=AddressWire.run) (fun xs => lift_logical a sz j xs h T)
    (fun _ _ => rfl) (Detector.startup a sz j z h T)
    (fun idx => Detector.basis a sz j z idx h T base)

theorem seeded_surrounds {t : ℕ} (coin : Coins p t) (base : Ietf.Primitives) :
    Surrounds a sz j z (PrivateCoins.eval coin) T (AddressWire.seeded coin) :=
  surrounds a sz j z _ T (g:=AddressWire.seeded coin) (fun xs => lift_seeded a sz j xs coin T)
    (fun r inv => Select.seeded a sz j z r T coin inv) (Detector.seeded_startup a sz j z T coin)
    (fun idx => Detector.seeded_basis a sz j z idx T coin base)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
