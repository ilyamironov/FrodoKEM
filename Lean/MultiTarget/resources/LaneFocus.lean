import LaneFiber
import RoutePackedHold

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

open QuantumSparseStorage (asTable sparseRead SparseKet)
open StructPort.Measured (sourcePort targetPort)
variable (h : Tape p) (T : Table p)

theorem Ready.middle_at (ok : Ready L e r) (x : I) (φ : State (Register p n)) :
    let f := UniformGate.Placement.put (H:=Header p) L.bank (st x).2
    let s : State (Register p (SpaceBank p m)) := WithLp.toLp 2 fun i => φ (f (mark₀ i))
    Assembly.gate h T (block L.middle) φ (st x) =
      (if e then Assembly.gate h T (block (StructPort.Route.query p m A s₀))
        else LinearIsometryEquiv.refl ℂ _) s (exposed m x) := by
  intro f s
  let t : State (Register p (SpaceBank p m+2)) := WithLp.toLp 2 fun i => φ (f i)
  have z := UniformGate.Placement.along h T L.bank (st x).2 (Bank.code p m A s₀)
    t φ (fun _ => rfl) (mark₀ (exposed m x))
  rw [ok.here x] at z
  exact z.trans (Bank.along h T m A s₀ e s t (fun _ => rfl) (exposed m x))

theorem Ready.middle_off (ok : Ready L false r) (x : I) (φ : State (Register p n)) :
    Assembly.gate h T (block L.middle) φ (staged L false r x) = φ (staged L false r x) :=
  (ok.middle_at h T x φ).trans (congrArg (fun i => φ i) (ok.here x))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
