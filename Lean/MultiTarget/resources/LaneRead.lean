import LaneView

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

theorem Layout.bank_bit (k : StructPort.Route.Pin (m+2) A s₀ K) :
    L.bank (Structural.Control.atBit (ix₀ k)) = L.pin (mapPin k) := by
  change L.pin (contact p m (Fin.castAdd 2 _)) = _
  simp [contact]

theorem Layout.bank_en :
    L.bank (Structural.Control.en (SpaceBank p m)) = L.face (sigAt p 0) := by
  change L.pin (contact p m (Fin.natAdd (SpaceBank p m) 0)) = _
  simp only [contact,Fin.addCases_right,ite_true]
  rfl

theorem Layout.bank_temp :
    L.bank (Structural.Control.tmp (SpaceBank p m)) = L.pin .tmp := by
  change L.pin (contact p m (Fin.natAdd (SpaceBank p m) 1)) = _
  simp [contact]

theorem Ready.bank_read (ok : Ready L e r) (x : I) (k : Fin (SpaceBank p m+2)) :
    (st x).2 (L.bank k) = (mark₀ (exposed m x)).2 k := by
  refine Fin.addCases ?_ ?_ k
  · intro i
    obtain ⟨j,rfl⟩ := (ix₀).surjective i
    change (st x).2 (L.bank (Structural.Control.atBit _)) =
      (mark₀ (exposed m x)).2 (Structural.Control.atBit _)
    rw [Structural.Control.source,Layout.bank_bit]
    simp only [exposed,StructPort.Route.live,StructPort.Route.before,StructPort.Route.at_ix]
    rcases j with j|j|j|j|j|j
    · change (st x).2 (L.face (group p (Fin.castAdd K j))) = _
      simp only [face_read,output_group]
      exact low _ _ j
    · rw [mapPin,staged_else x _ (L.out_aux _),ok.space]
      rfl
    · rw [mapPin,staged_else x _ (L.out_cell _),ok.cell]
      exact BitSparse.Packed.table_bits cx (V x).2.2 j
    · rw [mapPin,staged_else x _ (L.out_aux _),ok.space]
      rfl
    · rw [mapPin,staged_else x _ (L.out_aux _),ok.space]
      rfl
    · change (st x).2 (L.face (group p (Fin.natAdd A j))) = _
      simp only [face_read,output_group]
      exact high _ _ j
  · intro i
    fin_cases i
    · change (st x).2 (L.bank (Structural.Control.en (SpaceBank p m))) =
        (mark₀ (exposed m x)).2 (Structural.Control.en (SpaceBank p m))
      rw [Layout.bank_en,face_read,output_enable,Structural.Control.enable]
    · change (st x).2 (L.bank (Structural.Control.tmp (SpaceBank p m))) =
        (mark₀ (exposed m x)).2 (Structural.Control.tmp (SpaceBank p m))
      rw [Layout.bank_temp,staged_else x _ L.out_tmp,ok.tmp,Structural.Control.scratch]

theorem Layout.contains_cell (i : TableWire p A m) :
    ∃ j, L.bank j = L.pin (.cell i) := by
  obtain ⟨k,rfl⟩ := (BitSparse.Packed.tableOrder p m A).surjective i
  exact ⟨_,L.bank_bit (.inr (.inr (.inl k)))⟩

theorem Layout.contains_group (i : Fin (A+K)) :
    ∃ j, L.bank j = L.face (group p i) := by
  refine Fin.addCases ?_ ?_ i
  · exact fun k => ⟨_,L.bank_bit (.inl k)⟩
  · exact fun k => ⟨_,L.bank_bit (.inr (.inr (.inr (.inr (.inr k)))))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
