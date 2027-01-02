import ReaderGuardFold
import ReaderCellRank

/-! Scans for the marked slots, the cut bank and the cursor bank in
the detector terminal. All variable disjunctions use actual rank order. -/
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
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U C : ℕ → ℕ} {d : ℕ}
variable {W : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    {s j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (src : Counter (packetInput p U C true) d s)

abbrev Mark (p : Profile) := Derive p ⊕ Final p

def slotCount (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Source.Adaptive.Readout.Slot (U n) (C n))) :=
  ((users sz d p).mul (caps sz d p)).congr (by
    intros; simp only [Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_prod,Fintype.card_fin])

def dataCount (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Address p (U n) (C n) × Data p)) :=
  ((addressCount p sz d).mul (Counter.const (Fintype.card (Data p)))).congr (by
    intros; simp only [Fintype.card_prod])

def markCount (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Source.Adaptive.Readout.Slot (U n) (C n) × Mark p)) :=
  ((slotCount sz p d).mul (Counter.const (Fintype.card (Mark p)))).congr (by
    intros; simp only [Fintype.card_prod])

def scanMark (z : Labels p) : Scan p U C d :=
  let g := formulaGates p
  let i := Counter.reg (input:=packetInput p U C true) (d:=d+2) ⟨1,by omega⟩
  let offset := (Counter.const (Fintype.card (Mark p))).mul i
  let readPin (m : Mark p) : Scan p U C (d+2) :=
    Item.leaf g ((src.weakenBy 2).add
      ((dataCount sz p (d+2)).add ((Counter.const (Rank.position m)).add offset)))
  let noneBit := Item.bit (zero:=missing p) g (Read.const (input:=packetInput p U C true)
    (d:=d+2) false)
  Item.vector g (slotCount sz p d) (Item.either g
    (match z.derive with | none => noneBit | some v => readPin (.inl v))
    (match z.final with | none => noneBit | some v => readPin (.inr v)))

theorem scanMark_eq (w : ℕ) (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (z : Labels p) :
    (scanMark sz src z).val n x r =
      plan p (Device.consecutive (s n x r)) (markFormula (w:=w) (u:=U n) (c:=C n) z) := by
  have eq : markFormula (w:=w) (u:=U n) (c:=C n) z =
      anyOf (fun j => slotFormula j z) := by
    unfold markFormula anyOf
    rw [Source.Adaptive.Readout.slots,slot_order]
  rw [eq]
  unfold scanMark
  apply scanAny rfl
  intro i
  rcases z with ⟨_|b,_|c⟩ <;> rfl

def scanTransform : Scan p U C d :=
  let g := formulaGates p
  let i := Counter.reg (input:=packetInput p U C true) (d:=d+2) ⟨1,by omega⟩
  let pin := Item.leaf (zero:=missing p) g ((src.weakenBy 2).add
    ((dataCount sz p (d+2)).add ((markCount sz p (d+2)).add i)))
  Item.vector g (Counter.const (Fintype.card (Flag p))) (Item.both g pin
    (Item.bind (readValue (Flag p) i) (fun t => scanMark sz (src.weakenBy 2) (Source.Adaptive.Readout.labels t))))

theorem scanTransform_eq (w : ℕ) (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :
    (scanTransform sz src).val n x r = plan p (Device.consecutive (s n x r))
      (testFormula (w:=w) (u:=U n) (c:=C n) (.transform (p:=p))) := by
  rw [testFormula]
  unfold scanTransform
  apply scanAny rfl
  intro t
  apply scanBoth
  · rfl
  rw [bind_val]
  simp only [show ∀ a b r, atReg 1 (a::b::r) = b from fun _ _ _ => rfl,valueAt_pos]
  exact scanMark_eq sz (src.weakenBy 2) w n x _ (Source.Adaptive.Readout.labels t)

def scanWork (target : Counter (packetInput p U C true) d j) : Scan p U C d :=
  let g := formulaGates p
  let readPin {k} (i : Counter (packetInput p U C true) d k) : Scan p U C d :=
    Item.leaf g (src.add ((dataCount sz p d).add ((markCount sz p d).add
      ((Counter.const (Fintype.card (Flag p))).add i))))
  Item.both g (readPin (span a d)) (readPin target)

theorem scanWork_eq (target : Counter (packetInput p U C true) d j)
    (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (i : Fin (W n+1)) (eq : j n x r = i.val) :
    (scanWork a sz src target).val n x r = plan p (Device.consecutive (s n x r))
      (testFormula (u:=U n) (c:=C n) (.result (p:=p) i)) := by
  unfold scanWork
  rw [testFormula]
  apply scanBoth
  · change Streaming.Formula.leaf _ (_ + (_ + (_ + (_ + (W n+1))))) = _
    rw (occs:=.pos [1]) [← Fintype.card_fin (W n+1)]
    rfl
  · change Streaming.Formula.leaf _ (_ + (_ + (_ + (_ + j n x r)))) = _
    rw [eq]
    rfl


def scanCut (index : Counter (packetInput p U C true) d j) : Scan p U C d :=
  let w := span (C:=C) a d
  let rest := index.sub (w.add (Counter.const 2))
  Item.choose (Read.lt index (Counter.const 1))
    (Item.bit (formulaGates p) (Read.const false))
    (Item.choose (Read.lt index (w.add (Counter.const 1)))
      (scanWork a sz src (index.sub (Counter.const 1)))
      (Item.choose (Read.lt index (w.add (Counter.const 2)))
        (scanTransform sz src)
        (Item.bind (readValue (Flag p) rest) (fun t => scanMark sz src (Source.Adaptive.Readout.labels t)))))

theorem cut_reject (p : Profile) (w : ℕ) :
    Rank.position (Cut.reject : Cut p w) = 0 := rfl

theorem cut_result (p : Profile) (w : ℕ) (t : Fin (w+1)) :
    Rank.position (Cut.result t : Cut p w) = t.val+1 := rfl

theorem cut_transform (p : Profile) (w : ℕ) :
    Rank.position (Cut.transform : Cut p w) = w+1+1 := by
  change Fintype.card (Fin (w+1))+0+1 = _
  rw [Fintype.card_fin]

theorem cut_request (p : Profile) (w : ℕ) (t : Labels p) :
    Rank.position (Cut.request t : Cut p w) = w+1+(Rank.position (Source.Adaptive.Readout.pair t)+1)+1 := by
  change Fintype.card (Fin (w+1))+(Rank.position (Source.Adaptive.Readout.pair t)+1)+1 = _
  rw [Fintype.card_fin]

theorem scanCut_eq (index : Counter (packetInput p U C true) d j)
    (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (t : Cut p (W n)) (eq : j n x r = Rank.position t) :
    (scanCut a sz src index).val n x r = plan p (Device.consecutive (s n x r))
      (testFormula (u:=U n) (c:=C n) t) := by
  unfold scanCut
  rw [choose_val,choose_val,choose_val]
  simp only [decide_eq_true_eq,eq]
  cases t with
  | reject =>
    rw [cut_reject,ite_eq_left (by decide)]
    rfl
  | result i =>
    rw [cut_result,ite_eq_right (by omega),ite_eq_left (by omega)]
    apply scanWork_eq
    rw [eq,cut_result,Nat.add_sub_cancel]
  | transform =>
    rw [cut_transform,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact scanTransform_eq sz src _ n x r
  | request z =>
    rw [cut_request,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      bind_val,eq,cut_request]
    rw [show W n+1+(Rank.position (Source.Adaptive.Readout.pair z)+1)+1-(W n+1+2) = Rank.position (Source.Adaptive.Readout.pair z) by omega,
      valueAt_pos]
    exact scanMark_eq sz src _ n x r z


theorem target_rank {w u : ℕ} (z : Source.Cursors p w u) :
    Rank.position z / ((w+1)*((w+1)*(u*Source.localCard p))) = z.target.val := by
  let e := Source.stateEquiv p w u z
  have h := (split_rank e.1 e.2).1
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at h
  exact h

def scanResult : Scan p U C d :=
  let g := formulaGates p
  let i := Counter.reg (input:=packetInput p U C true) (d:=d+2) ⟨1,by omega⟩
  let w := span (C:=C) a (d+2)
  let tail := w.mul (w.mul ((users sz (d+2) p).mul (Counter.const (Source.localCard p))))
  let base := src.weakenBy 2
  let ports := portCount a sz (d+2)
  let cut := Item.leaf (zero:=missing p) g (base.add (ports.add i))
  let cursor := Item.leaf (zero:=missing p) g (base.add
    (ports.add ((cutCount a (d+2)).add i)))
  let done := Item.leaf (zero:=missing p) g (src.add ((portCount a sz d).add
    ((cutCount a d).add ((cursorCount a sz d).add
      (Counter.const (2*Fintype.card (Option (Source.Adaptive.Readout.Tag p))+1))))))
  Item.either g
    (Item.vector g (cutCount a d) (Item.both g cut (scanCut a sz base i)))
    (Item.both g done
      (Item.vector g (cursorCount a sz d)
        (Item.both g cursor (scanWork a sz base (i.div tail)))))

theorem scanResult_eq (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :
    (scanResult a sz src).val n x r = plan p (Device.consecutive (s n x r))
      (terminal p (W n) (U n) (C n)) := by
  unfold scanResult terminal
  apply scanEither
  · apply scanAny rfl
    intro t
    apply scanBoth
    · rfl
    exact scanCut_eq a sz (src.weakenBy 2) (Counter.reg ⟨1,by omega⟩) n x _ t rfl
  apply scanBoth
  · rw [plan,Device.consecutive,rank_last]
    rfl
  apply scanAny rfl
  intro z
  apply scanBoth
  · rfl
  apply scanWork_eq
  exact target_rank z

def detectorEnd (d : ℕ) : BatchAt p U C d (fun n _ _ =>
    normal p (fun _ : Unit => terminal p (W n) (U n) (C n))) := by
  apply Streaming.Formula.Batch.unitReader
  · intros; exact Fintype.card_unit
  · intros; rfl
  intro s src
  refine (scanResult a sz src).scan.congr ?_
  intro n x r _
  rw [unit_operand]
  exact scanResult_eq a sz src n x r

variable [∀ i, NeZero (U i)]

def finish (m : Dynamic.Task) : BatchAt p U C 3 (fun n _ r =>
    last p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r)) := by
  cases m with
  | boot => exact stepFinish a sz (fun _ => .boot)
  | pre => exact stepFinish a sz (fun r => .pre (atReg 2 r))
  | post => exact stepFinish a sz (fun r => .post (atReg 2 r))
  | probe | finalTest => exact detectorEnd a sz 3

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
