import PublicGenStart
import ReaderPublic
import ReaderGuardOrder

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source (Cipher)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime rows)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ}

/-! Decode each selected challenge from the public packet at its user
and slot offsets. The same read feeds challenge issuance and denial. -/

open Joint.Switch.Focus (challengeAt Challenge index0 index0_val)
section
variable [NeZero u] [NeZero c]

def slotVal (z : Packet p u c) (j : ℕ) :=
  Joint.Switch.Focus.challenge z (index0 u (j/c)) (index0 c (j%c))

def rowValue (a : Challenge p) : Cipher p × Field p := ((a.2.2.2.1,a.1),a.2.2.1)

theorem slotVal_eq (z : Packet p u c) (a : Readout.Slot u c) :
    rowValue (slotVal z (Rank.position a)) = rows z a := by
  obtain ⟨h₁,h₂⟩ := split_rank a.1 a.2
  simp only [Rank.position_fin,Fintype.card_fin] at h₁ h₂
  unfold slotVal
  rw [h₁,h₂,index0_val,index0_val]
  rfl

def sameAt (z : Packet p u c) (j k : ℕ) : Bool :=
  decide (j/c = k/c) && decide ((rowValue (slotVal z j)).1 = (rowValue (slotVal z k)).1)

theorem sameAt_eq (z : Packet p u c) (a b : Readout.Slot u c) :
    sameAt z (Rank.position a) (Rank.position b) =
      decide ((a.1,(rows z a).1) = (b.1,(rows z b).1)) := by
  have ha := (split_rank a.1 a.2).1
  have hb := (split_rank b.1 b.2).1
  rw [Fintype.card_fin] at ha hb
  rw [sameAt,slotVal_eq,slotVal_eq,ha,hb]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.val_inj]

end
variable (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v l h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}

def slotRead (idx : Counter In d v) :
    Read In d (fun i z r => rowValue (slotVal z (v i z r))) :=
  let cap := Address.number x d Expr.c
  (challengeAt (idx.div cap) ⟨x.users,x.caps⟩ (idx.mod cap)).map rowValue

def equalSlot (lhs : Counter In d s) (rhs : Counter In d v) :
    Read In d (fun i z r => sameAt z (s i z r) (v i z r)) :=
  let cap := Address.number x d Expr.c
  let same := Read.same (lhs.div cap) (rhs.div cap)
  (same.pair ((slotRead x lhs).pair (slotRead x rhs))).map
    (fun z => z.1 && decide (z.2.1.1 = z.2.2.1))
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
