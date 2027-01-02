import ReserveMap
import JoinBody

/-! The larger live-column condition gives the amplitudes of the old
register and zero on every point with nonzero scratch. For a circuit
installed from the old register this condition is exactly Machine.Body. -/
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


theorem recover {V : Unitary reg} (ok : Join.Body a sz j z h T V)
    (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    let out := V (sumState (load₀ A i) v)
    (∀ y, out (e y) =
      sumState (loaded a sz j z h T A i) ((tick₀ A i).eval Z v) y) ∧
    (∀ y, (¬ ∃ x, e x = y) → out y = 0) := by
  intro out
  dsimp only [out]
  rw [ok.superposition a sz j z h T A ha i hi v hv]
  refine ⟨pull_sum (pad_inj a sz j) _ _,?_⟩
  intro y hy
  have miss (x : actual) : y ≠ load₀ A i x := fun h => hy ⟨_,h.symm⟩
  simp [sumState,miss]

theorem body_of_along (b : Engine a sz) {f : AddressWire.Mode p D} {V : Unitary reg}
    (ha : Along e (gate h T (f (b.code j z))) V) :
    Join.Body a sz j z h T V ↔ Machine.Body a sz b j z h T f := by
  constructor
  · intro ok A hr i hi y hy
    exact (along_iff (pad_inj a sz j) ha _ (loaded a sz j z h T A i) _).mp (ok A hr i hi y hy)
  · intro ok A hr i hi y hy
    exact (along_iff (pad_inj a sz j) ha _ (loaded a sz j z h T A i) _).mpr (ok A hr i hi y hy)

/-- An installed legacy body satisfies both larger conditions exactly
when its original printer satisfies the original execution contract. -/
theorem executes_iff (b : Engine a sz) :
    Machine.ExecutesBody a sz b ↔
    (∀ i pkt priv table, Join.Body a sz i pkt priv table
      (gate priv table (AddressWire.run (Route.lift a sz i (b.code i pkt))))) ∧
    (∀ i pkt {r} (coin : Coins p r) table, Join.Body a sz i pkt (PrivateCoins.eval coin) table
      ((AddressWire.compile coin (Route.lift a sz i (b.code i pkt))).run table)) := by
  constructor
  · intro ok
    constructor
    · intro i pkt priv table
      exact (body_of_along a sz i pkt priv table b (f:=AddressWire.run)
        (lift_logical a sz i (b.code i pkt) priv table)).mpr (ok.ideal i pkt priv table)
    · intro i pkt r coin table
      exact (body_of_along a sz i pkt _ table b (f:=AddressWire.seeded coin)
        (lift_seeded a sz i (b.code i pkt) coin table)).mpr (ok.seeded i pkt coin table)
  · rintro ⟨ideal,seeded⟩
    constructor
    · intro i pkt priv table
      exact (body_of_along a sz i pkt priv table b (f:=AddressWire.run)
        (lift_logical a sz i (b.code i pkt) priv table)).mp (ideal i pkt priv table)
    · intro i pkt r coin table
      exact (body_of_along a sz i pkt _ table b (f:=AddressWire.seeded coin)
        (lift_seeded a sz i (b.code i pkt) coin table)).mp (seeded i pkt coin table)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
