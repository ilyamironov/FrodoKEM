import LaneFiber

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
local notation "run₀" => fun xs => Assembly.gate h T (block xs)

theorem Ready.prepare (ok : Ready L e r) (x : I) :
    Moves (run₀ L.front) (r x) (st x) := by
  have g := Moves.along (Panel.prepare_ok h T e (frameAt x))
    (UniformGate.Placement.along h T L.face (r x).2 _)
  rw [ok.original] at g
  exact g

theorem Ready.undo (ok : Ready L e r) (x : I) :
    Moves (run₀ L.back) (st x) (r x) := by
  have a := Moves.reverse (Panel.prepare_ok h T e (frameAt x))
  rw [← dagger_run] at a
  have g := a.along (UniformGate.Placement.along h T L.face (r x).2 _)
  rw [ok.original] at g
  exact g

theorem Ready.finish_off (ok : Ready L false r) (x : I) :
    Moves (run₀ L.finalStep) (r x) (r x) := by
  have g := Moves.along (Panel.finish_off h T (frameAt x))
    (UniformGate.Placement.along h T L.face (r x).2 _)
  rw [ok.original] at g
  exact g

theorem Ready.for_last (ok : Ready L e r) (x : I) :
    UniformGate.Placement.put L.face (r x).2 (Panel.input e (frameAt (previous h x))) =
      r (previous h x) := by
  apply UniformGate.Placement.put_eq
  · exact (ok.header _).symm
  · exact fun i => (ok.panel _ i).symm
  · intro k away
    by_cases ha : ∃ i, L.pin (.cell i) = k
    · obtain ⟨i,rfl⟩ := ha
      rw [ok.cell,ok.cell,previous,plug_visible]
    refine ok.same _ _ (recorded x _) ?_ (previous_work h x).symm k away (not_exists.mp ha)
    rw [plug_visible]

theorem Ready.finish_on (ok : Ready L true r) (x : I) :
    Moves (run₀ L.finalStep) (r (previous h x)) (r x) := by
  have f : frameAt (previous h x) = (Source.view p w ((Panel.lastPort h w).symm (V x).2.1)).1 := by
    simp only [frameAt,previous,plug_visible]
  have g := Moves.along (Panel.finish_on h T (V x).2.1)
    (UniformGate.Placement.along h T L.face (r x).2 _)
  rw [← f,ok.for_last h] at g
  change Moves _ _ (UniformGate.Placement.put L.face (r x).2 (Panel.input true (frameAt x))) at g
  rw [ok.original] at g
  exact g

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
