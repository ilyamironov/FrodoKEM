import PublicDecisionCompare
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
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


namespace Decision
open UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.PackedDetector (A F)
open Source.Adaptive.Readout.Hardware (route Room0 single)
open Joint.Switch.Focus (missing plan formulaGates fields fields_emit plan_size reverseTag)
open Address (layout pos number)
open Expr (K)
open Formula (Scanned Item)
variable (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}

open Source.Adaptive
open Source.Adaptive.Readout (both disj)
open Joint.Switch.Focus (safe index0 index0_val challengeAt fallbackAt plan_disj)
open Joint.Switch.Focus.Guard (slot_order)
open WideRead (atSlot requests)
open Selector (slotVal slotRead)

def selected (u c j : ℕ) [NeZero u] [NeZero c] : Readout.Slot u c :=
  (index0 u (j/c), index0 c (j%c))

theorem selected_eq {u c : ℕ} [NeZero u] [NeZero c] (j : Readout.Slot u c) :
    selected u c (Rank.position j) = j := by
  obtain ⟨hu,hc⟩ := split_rank j.1 j.2
  simp only [Rank.position_fin,Fintype.card_fin] at hu hc
  rw [selected,hu,hc,index0_val,index0_val]

def live : Scan x d (fun _ _ _ => .var WideRead.live) :=
  Address.fixed x (Address.enable x.p)

def slotAt (user : Counter In d s) (slot : Counter In d v) :
    Scan x d (fun i z r => atSlot z (index0 (x.u i) (s i z r))
      (selected (x.u i) (x.c i) (v i z r))) :=
  let c := number x d Expr.c
  let row := slot.div c
  let data := challengeAt row ⟨x.users,x.caps⟩ (slot.mod c)
  let pre := data.map (fun a => TwoMarks.pad a.2.1 a.2.2.2.2)
  let msg := data.map (fun a => a.2.2.2.2)
  let salt := data.map Prod.fst
  let ct := (slotRead x slot).map Prod.fst
  let key := fallbackAt user ⟨x.users,x.caps⟩
  let fallback := (key.pair pre).map (fun v => decide (v.1 = v.2))
  let fresh := conj x (compareDigests x user row)
    (conj x (compareMessage x msg) (compareSalt x salt))
  let check := mux x (live x) (comparePre x pre) (value x fallback)
  join x (conj x (live x) fresh) (conj x (compareCipher x ct) check)

def each (d : ℕ) : Counter In (d+2) (fun _ _ r => atReg 1 r) :=
  Counter.reg ⟨1,by omega⟩

def search (user : Counter In d s) :
    Scan x d (fun i z r => disj (atSlot z (index0 (x.u i) (s i z r))) (Readout.slots (x.u i) (x.c i))) := by
  let all : Counter In d (fun i _ _ => Fintype.card (Readout.Slot (x.u i) (x.c i))) :=
    (number x d (Expr.u*Expr.c)).congr (by
      intro i z r _
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      rfl)
  let body := slotAt x user.weaken.weaken (each x d)
  refine (Scanned.vector G all body).congr ?_
  intro i z r _
  have order : Readout.slots (x.u i) (x.c i) = Rank.ordered (Readout.Slot (x.u i) (x.c i)) := slot_order _ _
  dsimp only
  rw [plan_disj,order,Rank.ordered,Formula.vector,List.map_ofFn]
  apply congrArg (Formula.disj G)
  apply congrArg List.ofFn
  funext j
  change plan x.p (pos x i z) (atSlot z (index0 (x.u i) (s i z r))
    (selected (x.u i) (x.c i) j.val)) = _
  have e := selected_eq (Rank.enum (Readout.Slot (x.u i) (x.c i)) j)
  rw [Rank.position_enum] at e
  rw [e]
  rfl

def userRead (user : Counter In d s) :
    Scan x d (fun i z r => .var (WideRead.user (index0 (x.u i) (s i z r)))) :=
  leaf x (wire:=fun i z r => WideRead.user (index0 (x.u i) (s i z r)))
    ((number x d Address.userBase).add (safe user x.users)) (fun i z _ => Address.user_eq x i z _)

def scanUsers : Scan x d (fun _ z _ => requests z) := by
  let idx := each x d
  let body := conj x (userRead x idx) (search x idx)
  refine (Scanned.vector G (number x d Expr.u) body).congr ?_
  intro i z r _
  dsimp only
  rw [requests,plan_disj,List.finRange,List.map_ofFn,Formula.vector]
  apply congrArg (Formula.disj G)
  apply congrArg List.ofFn
  funext j
  change plan x.p (pos x i z) (both (.var (WideRead.user (index0 (x.u i) j.val)))
    (disj (atSlot z (index0 (x.u i) j.val)) (Readout.slots (x.u i) (x.c i)))) = _
  erw [index0_val (x.u i) j]
  rfl

end Decision
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
