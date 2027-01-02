import LaneEnds
import LaneMiddle

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

open BitSparse.Read (plug plug_visible plug_history)
local notation "I" => Label p w d
local notation "V" => Control.visible (Base p w) (Entry p w) d
local notation "wt" => Physical.cost p w d
variable {L : Layout p m n} {e : Bool} {r : Label p w d → Register p n}
local notation "st" => staged L e r
local notation "mark₀" => Structural.Control.tag e false

variable (h : Tape p) (T : Table p)

theorem Ready.off (ok : Ready L false r) (x : I) :
    Moves (Assembly.gate h T (block L.program)) (r x) (r x) := by
  rw [Layout.program,HeaderGate.concat_gate,HeaderGate.concat_gate,HeaderGate.concat_gate]
  exact (((ok.prepare h T x).next (ok.middle_off h T x)).next (ok.undo h T x)).next
    (ok.finish_off h T x)

theorem Ready.on (ok : Ready L true r) (x : I) (hx : wt x ≤ m+1)
    (φ : State (Register p n)) (ψ : State I)
    (agree : ∀ y, wt y ≤ m+2 → φ (r y) = ψ y) :
    Assembly.gate h T (block L.program) φ (r x) =
      BitSparse.Read.meaning h w d ψ (previous h x) := by
  rw [Layout.program,HeaderGate.concat_gate,HeaderGate.concat_gate,HeaderGate.concat_gate]
  simp only [LinearIsometryEquiv.trans_apply]
  rw [ok.finish_on h T x,ok.undo h T (previous h x)]
  apply ok.middle_on
  · rwa [previous_cost]
  intro y hy
  exact (ok.prepare h T y φ).trans (agree y hy)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
