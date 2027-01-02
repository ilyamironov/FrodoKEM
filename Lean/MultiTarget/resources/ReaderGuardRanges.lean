import ReaderGuardAction

/-! Locate the bank at a cell rank. The final three banks share the
same displacement on a transition. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c k : ℕ}

inductive Zone where
  | port | halted | cursor | tag | before | rest

instance : Fintype Zone where
  elems := {.port,.halted,.cursor,.tag,.before,.rest}
  complete i := by cases i <;> simp

def bank (p : Profile) (w u c k i : ℕ) : Zone :=
  let j := i - Fintype.card (PortBit p w u c)
  let l := j - Fintype.card (Cut p w)
  let t := l - Fintype.card (Source.Cursors p w u)
  let h := (2*k+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p))
  if i < Fintype.card (PortBit p w u c) then .port
  else if j < Fintype.card (Cut p w) then .halted
  else if l < Fintype.card (Source.Cursors p w u) then .cursor
  else if t < h then .tag
  else if t-h < k+1 then .before
  else .rest

def zone : Cell p w u c k → Zone
  | .port _ => .port
  | .halted _ => .halted
  | .cursor _ => .cursor
  | .tag _ _ => .tag
  | .before _ => .before
  | _ => .rest

theorem bank_position (i : Cell p w u c k) :
    bank p w u c k (Rank.position i) = zone i := by
  have no (a b : ℕ) : ¬ a+b < a := Nat.not_lt.mpr (Nat.le_add_right _ _)
  cases i <;> simp only [zone,bank,rank_port,rank_halted,rank_cursor,rank_tag,rank_before,
    rank_last,rank_number,rank_refusal,no,Nat.add_sub_cancel_left,ite_false]
  · exact ite_eq_left (Rank.position_lt _)
  · exact ite_eq_left (Rank.position_lt _)
  · exact ite_eq_left (Rank.position_lt _)
  · rename_i j x
    apply ite_eq_left
    let n := Fintype.card (Option (Source.Adaptive.Readout.Tag p))
    have lt : Rank.position x < n := Rank.position_lt x
    have h := Nat.mul_le_mul_left n j.isLt
    rw [Nat.mul_succ,Nat.mul_comm n (2*k+2)] at h
    change Rank.position x + n*j.val < (2*k+2)*n
    omega
  · rename_i j
    exact ite_eq_left j.isLt

theorem same_position {A : Type} [Fintype A] [Rank A] (x y : A) :
    Rank.position x = Rank.position y ↔ x = y := by
  constructor
  · intro e
    exact (Rank.enum A).symm.injective (Fin.ext e)
  · exact congrArg Rank.position

variable {U W C : ℕ → ℕ} {d : ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    {s m j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (src : Counter (packetInput p U C true) d s)
    (bound : Counter (packetInput p U C true) d m)
    (dst : Counter (packetInput p U C true) d j)

def readZone : Read (packetInput p U C true) d
    (fun n x r => bank p (W n) (U n) (C n) (m n x r) (j n x r)) :=
  let ports := portCount a sz d
  let cuts := cutCount (C:=C) a d
  let cursors := cursorCount a sz d
  let tags := (((Counter.const 2).mul bound).add (Counter.const 2)).mul
    (Counter.const (Fintype.card (Option (Source.Adaptive.Readout.Tag p))))
  let l := dst.sub ports
  let t := l.sub cuts
  let q := t.sub cursors
  let b := Read.lt (q.sub tags) (bound.add (Counter.const 1))
  (((Read.lt dst ports).pair ((Read.lt l cuts).pair ((Read.lt t cursors).pair
    ((Read.lt q tags).pair b)))).map (fun v =>
      if v.1 then Zone.port else if v.2.1 then Zone.halted else if v.2.2.1 then Zone.cursor
      else if v.2.2.2.1 then Zone.tag else if v.2.2.2.2 then Zone.before else Zone.rest)).congr
    (by intros; simp only [decide_eq_true_eq,bank])

def scanHold : Scan p U C d :=
  let g := formulaGates p
  Item.bind (readZone a sz bound dst) (fun z =>
    match z with
    | .port | .halted => Item.leaf g (src.add dst)
    | _ => Item.bit g (Read.const false))

def haltRank (p : Profile) (w : ℕ) : Cut p 0 → ℕ
  | .reject => 0
  | .result _ => 1
  | .transform => w+1+1
  | .request z => w+1+(Rank.position (Source.Adaptive.Readout.pair z)+1)+1

theorem haltRank_eq (p : Profile) (w : ℕ) (t : Cut p 0) :
    haltRank p w t = Rank.position (widenCut w t) := by
  cases t <;> try rfl
  · change w+1+1 = Fintype.card (Fin (w+1))+0+1
    rw [Fintype.card_fin]
  · rename_i z
    change w+1+(Rank.position (Source.Adaptive.Readout.pair z)+1)+1 =
      Fintype.card (Fin (w+1))+(Rank.position (Source.Adaptive.Readout.pair z)+1)+1
    rw [Fintype.card_fin]

def readHalt (t : Cut p 0) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => haltRank p (W n) t) := by
  cases t with
  | reject => exact Counter.const 0
  | result _ => exact Counter.const 1
  | transform => exact (span a d).add (Counter.const 1)
  | request z =>
    exact ((span a d).add (Counter.const (Rank.position (Source.Adaptive.Readout.pair z)+1))).add (Counter.const 1)

def scanStop (t : Cut p 0) : Scan p U C d :=
  let g := formulaGates p
  Item.bind (readZone a sz bound dst) (fun z =>
    match z with
    | .port => Item.leaf g (src.add dst)
    | .halted => Item.bit g (Read.same ((portCount a sz d).add (readHalt a t d)) dst)
    | _ => Item.bit g (Read.const false))

variable (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (i : Cell p (W n) (U n) (C n) (m n v r)) (e : j n v r = Rank.position i)

include e in
theorem scanHold_eq :
    (scanHold a sz src bound dst).val n v r =
      plan p (Device.consecutive (s n v r)) (hold i) := by
  rw [scanHold,bind_val,e,bank_position]
  cases i <;> try rfl
  all_goals simp only [zone,Item.leaf,Item.ofScan,e,hold,plan,Device.consecutive,
    rank_port,rank_halted]

include e in
theorem scanStop_eq (t : Cut p 0) :
    (scanStop a sz src bound dst t).val n v r =
      plan p (Device.consecutive (s n v r)) (stop (widenCut (W n) t) i) := by
  rw [scanStop,bind_val,e,bank_position]
  cases i <;> try rfl
  all_goals simp only [zone,Item.leaf,Item.bit,Item.ofScan,e,stop,finalBit,plan,
    Device.consecutive,rank_port,rank_halted,haltRank_eq,Nat.add_right_inj,same_position]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
