import LaneRead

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

open StructPort.Measured (retain)
local notation "R₀" => Source.Wires p w × DB (Derive p) (Seed p)

theorem recorded (x : I) (i : R₀) :
    records (emptyEntry p w) d x = records (emptyEntry p w) d (plug d x i) := by
  funext j
  simp only [Physical.records,plug_history]

theorem Ready.transport (ok : Ready L e r) (x : I) (i : R₀)
    (ret : retain i.1 = retain (V x).2.1) :
    UniformGate.Placement.put L.bank (st x).2 (mark₀ (exposed m (plug d x i))) =
      st (plug d x i) := by
  apply UniformGate.Placement.put_eq
  · rfl
  · exact fun j => (ok.bank_read _ j).symm
  · intro k out
    by_cases h : ∃ t, L.face t = k
    · obtain ⟨t,rfl⟩ := h
      rw [face_read,face_read]
      apply output_else
      · rw [plug_visible]
        exact (congrArg Prod.fst ret).symm
      intro j eq
      obtain ⟨l,hl⟩ := L.contains_group j
      exact out l (hl.trans (congrArg L.face eq))
    · have away := not_exists.mp h
      rw [staged_else _ k away,staged_else _ k away]
      refine ok.same _ _ (recorded x i) ?_ ?_ k away ?_
      · rw [plug_visible]
      · rw [plug_visible]
        exact (congrArg Prod.snd ret).symm
      intro j eq
      obtain ⟨l,hl⟩ := L.contains_cell j
      exact out l (hl.trans eq)

theorem Ready.here (ok : Ready L e r) (x : I) :
    UniformGate.Placement.put L.bank (st x).2 (mark₀ (exposed m x)) = st x := by
  have eq := ok.transport x (V x).2 rfl
  rw [BitSparse.Packed.plug_self] at eq
  exact eq

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
