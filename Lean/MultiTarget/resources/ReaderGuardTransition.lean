import ReaderGuardWrite
import ReaderGuardLookup

/-! Assemble the disjunction over all action keys. In a pulse device,
a second loop ranges over keys paired with the current clock. -/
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
variable {p : Profile} {U W C : ℕ → ℕ} {d : ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    {s m j b : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (src : Counter (packetInput p U C true) d s)
    (bound : Counter (packetInput p U C true) d m)
    (dst : Counter (packetInput p U C true) d j)
    (branch : Counter (packetInput p U C true) d b)
    [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

theorem plan_extend {I J : Type} [Fintype I] [Rank I] [Fintype J] [Rank J]
    (p : Profile) (s : ℕ) (f : Expr I) :
    plan p (Device.consecutive s) (Pulse.extend (J:=J) f) =
      plan p (Device.consecutive s) f := by
  induction f with
  | var i => rfl
  | bit v => rfl
  | lut f a b c ha hb hc => rw [Pulse.extend,plan,ha,hb,hc,plan]

def scanSend (op : Source.Opcode p) : Scan p U C d :=
  let g := formulaGates p
  let idx := Counter.reg (input:=packetInput p U C true) (d:=d+2) ⟨1,by omega⟩
  let ext := bound.weakenBy 2
  let base := src.weakenBy 2
  let guardRow := scanGuard a sz base idx (ext.add (Counter.const 1)) op
  let writeRow := scanCell a sz base idx ext (dst.weakenBy 2) op
  Item.either g (scanHold a sz src bound dst)
    (Item.vector g (keyCount a sz d) (Item.both g guardRow writeRow))

theorem scanSend_eq (op : Source.Opcode p) (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (i : Cell p (W n) (U n) (C n) (m n v r)) (e : j n v r = Rank.position i) :
    (scanSend a sz src bound dst op).val n v r =
      plan p (Device.consecutive (s n v r)) (sendBit op i) := by
  unfold scanSend sendBit
  apply scanEither (scanHold_eq a sz src bound dst n v r i e)
  apply scanAny rfl
  intro z
  let ctx := (Fintype.card (Key p (W n) (U n) (C n))-1-Rank.position z)::Rank.position z::r
  apply scanBoth
  · exact scanGuard_eq a sz (src.weakenBy 2) (Counter.reg ⟨1,by omega⟩)
      ((bound.weakenBy 2).add (Counter.const 1)) n v ctx z rfl op
  exact scanCell_eq a sz (src.weakenBy 2) (Counter.reg ⟨1,by omega⟩)
    (bound.weakenBy 2) (dst.weakenBy 2) n v ctx z rfl i e op

def scanPick {l t : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (key : Counter (packetInput p U C true) d l)
    (time : Counter (packetInput p U C true) d t)
    (op : Source.Opcode p) (reader : NextReader a C op) : Scan p U C d :=
  let g := formulaGates p
  let more := bound.add (Counter.const 1)
  let pos := src.add ((cellCount a sz more).add (time.add (Counter.const 1)))
  let hit := reader branch dst key time
  Item.both g (scanGuard a sz src key more op)
    (Item.both g (Item.leaf g pos) (Item.bit g hit.reader))

theorem scanPick_eq {l t : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (key : Counter (packetInput p U C true) d l)
    (time : Counter (packetInput p U C true) d t) (op : Source.Opcode p)
    (reader : NextReader a C op)
    (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (i : Option (Pulse.Time (4*a.uniform.time n))) (e : j n v r = Rank.position i)
    (z : Key p (W n) (U n) (C n)) (h : l n v r = Rank.position z)
    (y : Pulse.Time (4*a.uniform.time n)) (q : t n v r = Rank.position y) :
    (scanPick a sz src bound dst branch key time op reader).val n v r =
      plan p (Device.consecutive (s n v r)) (Pulse.selector (k:=m n v r)
        (predicate p (W n) (U n) (a.uniform.time n) (b n v r)) op i (z,y)) := by
  unfold scanPick Pulse.selector
  apply scanBoth
  · rw [plan_extend]
    exact scanGuard_eq a sz src key (bound.add (Counter.const 1)) n v r z h op
  apply scanBoth
  · simp only [Item.leaf,Item.ofScan,q]
    rfl
  · simp only [Item.bit,Item.ofScan,(reader branch dst key time).eq n v r i z y e h q]
    rfl

def scanClock (op : Source.Opcode p) (reader : NextReader a C op) : Scan p U C d :=
  let g := formulaGates p
  let pos := src.add (cellCount a sz (bound.add (Counter.const 1)))
  let prev := Item.both (zero:=missing p) g (Item.leaf g pos)
    (Item.bit g (Read.same dst (Counter.const 0)))
  let idx := Counter.reg (input:=packetInput p U C true) (d:=d+2) ⟨1,by omega⟩
  let clock := timeCount (C:=C) a (d+2)
  let body := scanPick a sz (src.weakenBy 2) (bound.weakenBy 2) (dst.weakenBy 2)
    (branch.weakenBy 2) (idx.div clock) (idx.mod clock) op reader
  Item.either g prev (Item.vector g ((keyCount a sz d).mul (timeCount a d)) body)

theorem scanClock_eq (op : Source.Opcode p) (reader : NextReader a C op)
    (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (i : Option (Pulse.Time (4*a.uniform.time n))) (e : j n v r = Rank.position i) :
    (scanClock a sz src bound dst branch op reader).val n v r =
      plan p (Device.consecutive (s n v r))
        (Pulse.layer (k:=m n v r) (c:=C n)
          (predicate p (W n) (U n) (a.uniform.time n) (b n v r)) op (.inr i)) := by
  unfold scanClock
  rw [Pulse.layer]
  apply scanEither
  · apply scanBoth
    · rfl
    simp only [Item.bit,Item.ofScan,e,plan]
    cases i <;> simp
  refine scanAny ?_ ?_
  · exact (Fintype.card_prod _ _).symm
  rintro ⟨z,t⟩
  let total := Fintype.card (Key p (W n) (U n) (C n) × Pulse.Time (4*a.uniform.time n))
  let ctx := (total-1-Rank.position (z,t))::Rank.position (z,t)::r
  let idx := Counter.reg (input:=packetInput p U C true) (d:=d+2) ⟨1,by omega⟩
  let clock := timeCount (C:=C) a (d+2)
  exact scanPick_eq a sz (src.weakenBy 2) (bound.weakenBy 2) (dst.weakenBy 2)
    (branch.weakenBy 2) (idx.div clock) (idx.mod clock) op reader n v ctx i e z
    (split_rank z t).1 t (split_rank z t).2

def scanPulse (op : Source.Opcode p) (reader : NextReader a C op) : Scan p U C d :=
  let cells := cellCount a sz bound
  Item.choose (Read.lt dst cells) (scanSend a sz src bound dst op)
    (scanClock a sz src bound (dst.sub cells) branch op reader)

theorem scanPulse_eq (op : Source.Opcode p) (reader : NextReader a C op)
    (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (i : Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (m n v r))
    (e : j n v r = Rank.position i) :
    (scanPulse a sz src bound dst branch op reader).val n v r =
      plan p (Device.consecutive (s n v r)) (Pulse.layer
        (predicate p (W n) (U n) (a.uniform.time n) (b n v r)) op i) := by
  rw [scanPulse,choose_val]
  simp only [decide_eq_true_eq,e]
  cases i with
  | inl i =>
    rw [Rank.position_inl,ite_eq_left (Rank.position_lt i),Pulse.layer,plan_extend]
    exact scanSend_eq a sz src bound dst op n v r i e
  | inr i =>
    rw [Rank.position_inr,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    apply scanClock_eq
    rw [e,Rank.position_inr,Nat.add_sub_cancel_left]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
