import LaneCleanCore
import LaneVerify

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p

open Control.Structural Physical
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "padded" => Label p W (2*Q)
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Detector.link a sz j z (cleanAt v x)

variable (h : Tape p) (T : Table p)
local notation "v₀" => Stage.context z h T
local notation "g₀" => Prod.fst (Wire.splitTape p h)
local notation "b₀" => Stage.blank p
local notation "op" => Coherent.output (w:=W) v₀ T g₀ b₀ (2*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o => link₀ (opv o)
local notation "lane" => fun i => (some (Pulse.Code.lanePost,i) : O)

/-- Canonical coordinates of the common register, including the instruction,
clean buses, and the uncomputed enable flag. -/
def lanePoint (i : ℕ) (x : padded) : reg := pt (lane i) x

/-- A single live lane consumes at most one new sparse slot. -/
theorem lane_support (i : ℕ) (v : State padded)
    (hv : SparseDB.Within cost₀ (4*Q) v) :
    SparseDB.Within cost₀ (4*Q+1) (op (lane i) v) := by
  intro y high
  rw [lane_row]
  apply (BitSparse.Read.support h W (2*Q)).go _ v hv
  rw [previous_cost]
  exact high

theorem clean_of_implements {V R : Unitary reg}
    (ok : Implements a sz j z h T .lanePost V) (adj : R = V.symm)
    (i : ℕ) (hi : i ≤ 4*Q) :
    CleanRun cost₀ (4*Q) (lanePoint a sz j z i) (op (lane i)) V R := by
  have valid : dec (opv (lane i)) = lane i := by
    apply Pulse.Payload.roundtrip
    intro _ k e
    have ik : i = k := congrArg Prod.snd (Option.some.inj e)
    exact ik ▸ hi
  refine clean_of_cells _ _ _ _ _ _ ?_ (lane_support a j z h T i) ?_ adj
  · intro x y hx hy e
    exact Route.OpcodeLive.faithful a sz j z (lane i) x y (by omega) (by omega)
      (congrArg (Route.pad a sz j) e)
  · intro x hx y hy
    exact ok.active (lane i) rfl valid x (by omega) y (by omega)

local notation "xs" => Engine.code (wrapped a sz (layout a sz) (layout_val a sz)) j z

theorem clean_ideal (i : ℕ) (hi : i ≤ 4*Q) :
    CleanRun cost₀ (4*Q) (lanePoint a sz j z i) (op (lane i))
      (Assembly.gate h T (AddressWire.run xs))
      (Assembly.gate h T (AddressWire.run (AddressWire.dagger xs))) :=
  clean_of_implements a sz j z h T ((verified a sz).ideal j z h T)
    (AddressWire.dagger_run xs h T) i hi

theorem clean_seeded {t : ℕ} (c : Coins p t) (i : ℕ) (hi : i ≤ 4*Q) :
    CleanRun cost₀ (4*Q) (lanePoint a sz j z i)
      (Coherent.output (w:=W) (Stage.context z (PrivateCoins.eval c) T) T
        (Wire.splitTape p (PrivateCoins.eval c)).1 (Stage.blank p) (2*Q) (lane i))
      ((AddressWire.compile c xs).run T)
      ((AddressWire.compile c (AddressWire.dagger xs)).run T) :=
  clean_of_implements a sz j z _ T ((verified a sz).physical j z c T)
    (AddressWire.compile_adjoint c T xs) i hi

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
