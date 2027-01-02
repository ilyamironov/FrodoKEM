import LanePanel
import LaneBank
import LowSwitch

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

abbrev SpaceBank (p : Profile) (m : ℕ) :=
  StructPort.Route.wiresUsed m (addressWidth p) (spill p)
abbrev Extra (p : Profile) (m : ℕ) := BitSparse.Packed.Blanks p m (addressWidth p)

inductive Site (p : Profile) (m : ℕ)
  | face (k : Fin (Panel.width p))
  | cell (t : TableWire p (addressWidth p) m)
  | aux (u : Extra p m)
  | tmp

def sigAt (p : Profile) (i : Fin (1 + Panel.sig p)) : Fin (Panel.width p) :=
  HeaderGate.address 1 (Panel.size p+3) (Fin.natAdd (Panel.raw p) i)

def group (p : Profile) (i : Fin (addressWidth p + StructPort.Route.extra (spill p))) : Fin (Panel.width p) :=
  sigAt p (Fin.natAdd 1 (Fin.natAdd (bits p) i))

def mapPin : StructPort.Route.Pin (m+2) A s₀ K → Site p m
  | .inl i => .face (group p (Fin.castAdd _ i))
  | .inr (.inl i) => .aux (.inl i)
  | .inr (.inr (.inl i)) => .cell (BitSparse.Packed.tableOrder p m A i)
  | .inr (.inr (.inr (.inl i))) => .aux (.inr (.inl i))
  | .inr (.inr (.inr (.inr (.inl i)))) => .aux (.inr (.inr i))
  | .inr (.inr (.inr (.inr (.inr i)))) => .face (group p (Fin.natAdd A i))

def contact (p : Profile) (m : ℕ) : Fin (SpaceBank p m + 2) → Site p m :=
  Fin.addCases (fun i => mapPin ((StructPort.Route.ix (m+2) (addressWidth p) (spill p) (StructPort.Route.extra (spill p))).symm i))
    (fun k => if k = 0 then .face (sigAt p 0) else .tmp)

theorem sig_inj (p : Profile) : Function.Injective (sigAt p) := by
  intro i j e
  simpa [sigAt,HeaderGate.address] using e

theorem group_inj (p : Profile) : Function.Injective (group p) := by
  intro i j e
  simpa [group,(sig_inj p).eq_iff] using e

theorem mapPin_inj : Function.Injective (mapPin (p:=p) (m:=m)) := by
  rintro (i|i|i|i|i|i) (k|k|k|k|k|k) e <;>
    simp [mapPin,(group_inj p).eq_iff,Physical.Suffix.ne] at e ⊢ <;>
      first | exact e | exact (BitSparse.Packed.tableOrder p m A).injective e | exact (Physical.Suffix.ne _ _ e.symm).elim

theorem contact_inj : Function.Injective (contact p m) := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro c
  · simp [contact,mapPin_inj.eq_iff]
  · obtain ⟨k,rfl⟩ := (ix₀).surjective a
    rcases k with k|k|k|k|k|k <;> fin_cases c <;>
      simp [contact,mapPin,group,(sig_inj p).eq_iff] <;>
      intro h <;> have e := congrArg Fin.val h <;> simp at e
  · obtain ⟨k,rfl⟩ := (ix₀).surjective c
    rcases k with k|k|k|k|k|k <;> fin_cases a <;>
      simp [contact,mapPin,group,(sig_inj p).eq_iff] <;>
      intro h <;> have e := congrArg Fin.val h <;> simp at e <;> omega
  · fin_cases a <;> fin_cases c <;> simp [contact]

structure Layout (p : Profile) (m n : ℕ) where
  pin : Site p m ↪ Fin n

def Layout.face (L : Layout p m n) : Fin (Panel.width p) ↪ Fin n :=
  ⟨fun i => L.pin (.face i),by intro i j h;simpa using h⟩

def Layout.bank (L : Layout p m n) : Fin (SpaceBank p m + 2) ↪ Fin n :=
  (Function.Embedding.mk (contact p m) contact_inj).trans L.pin

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
