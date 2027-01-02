import ReaderGuardCommand

/-! The cursor, tag, refusal, counter and input port tests selected by
a mixed-radix instruction key. -/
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
variable {p : Profile} {U W C : ℕ → ℕ} {d : ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    {s k m : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (src : Counter (packetInput p U C true) d s)
    (index : Counter (packetInput p U C true) d k)
    (bound : Counter (packetInput p U C true) d m)

def portAddress (x : Fixed p) (u c i j : ℕ) : Access p → ℕ
  | .challenge => if x.someSlot then j-1+c*i+1 else 0
  | .submit ct =>
    if x.denied then 0 else match x.tags.1 with
    | some (.selection v) => u*c+(Rank.position (ct,v) + Fintype.card (Query p)*i)+1
    | _ => 0
  | _ => 0

theorem address_position {w u c : ℕ} (z : Key p w u c) (e : Access p) :
    portAddress (fixed z) u c z.1.user.val (Rank.position z.2.2.2.1) e =
      Rank.position (address z.2.2.2.1 z.2.2.2.2.1 z.2.2.1.1
        (Access.command (w:=w) z.1.user e)) := by
  rcases z with ⟨r,zero,⟨t,t'⟩,j,d,a⟩
  cases e with
  | idle | transform | observe => rfl
  | challenge =>
    cases j with
    | none => rfl
    | some f =>
      change f.val+1-1+c*r.user.val+1 = f.val+Fintype.card (Fin c)*r.user.val+1
      rw [Nat.add_sub_cancel,Fintype.card_fin]
  | submit ct =>
    cases d
    · rcases t with _|(_|v|_) <;> try rfl
      change u*c+(Rank.position (ct,v) + Fintype.card (Query p)*r.user.val)+1 =
        Fintype.card (Source.Adaptive.Readout.Slot u c)+(Rank.position (ct,v) + Fintype.card (Query p)*r.user.val)+1
      simp only [Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_prod,Fintype.card_fin]
    · rfl

def readAddress (x : Fixed p) (e : Access p) :
    Counter (packetInput p U C true) d (fun n z r => portAddress x (U n) (C n)
      (keyUser p (W n) (U n) (C n) (k n z r)) (keySlot p (C n) (k n z r)) e) := by
  let i := readUser a sz index
  let c := caps sz d p
  let one := Counter.const (input:=packetInput p U C true) (d:=d) 1
  cases e with
  | idle | transform | observe => exact Counter.const 0
  | challenge =>
    simp only [portAddress]
    by_cases h : x.someSlot
    · simp only [h,ite_true]
      exact (((readSlot sz index).sub one).add (c.mul i)).add one
    · simp only [h,Bool.false_eq_true,ite_false]
      exact Counter.const 0
  | submit ct =>
    simp only [portAddress]
    cases x.denied
    · rcases x.tags.1 with _|(_|v|_) <;> try exact Counter.const 0
      exact (((users sz d p).mul c).add ((Counter.const (Rank.position (ct,v))).add
        ((Counter.const (Fintype.card (Query p))).mul i))).add one
    · exact Counter.const 0

def eqTest (b : Scan p U C d) (v : Bool) : Scan p U C d :=
  let g := formulaGates p
  let off : Scan p U C d := Item.bit g (Read.const false)
  Item.lut g (Read.const (fun x _ _ => decide (x = v))) b off off

def numberTest (x : Fixed p) (e : Access p) : Scan p U C d :=
  match e with
  | .challenge =>
    let pins := ((caps sz d p).add (Counter.const 1)).mul (readUser a sz index)
    let row := (readSlot sz index).add pins
    let tags := (((Counter.const 2).mul bound).add (Counter.const 2)).mul
      (Counter.const (Fintype.card (Option (Source.Adaptive.Readout.Tag p))))
    let rest := (bound.add (Counter.const 1)).add ((Counter.const 1).add row)
    Item.leaf (formulaGates p) (src.add ((portCount a sz d).add ((cutCount a d).add
      ((cursorCount a sz d).add (tags.add rest)))))
  | _ => Item.bit (formulaGates p) (Read.const (!x.someSlot))

def refusalTest (x : Fixed p) (e : Access p) : Scan p U C d :=
  match e with
  | .submit ct =>
    let cap := (caps sz d p).add (Counter.const 1)
    let bank := (users sz d p).mul cap
    let pins := (Counter.const (Fintype.card (Source.Cipher p))).mul (readUser a sz index)
    let row := bank.add ((Counter.const (Rank.position ct)).add pins)
    let tags := (((Counter.const 2).mul bound).add (Counter.const 2)).mul
      (Counter.const (Fintype.card (Option (Source.Adaptive.Readout.Tag p))))
    let rest := (bound.add (Counter.const 1)).add ((Counter.const 1).add row)
    eqTest (Item.leaf (formulaGates p) (src.add ((portCount a sz d).add ((cutCount a d).add
      ((cursorCount a sz d).add (tags.add rest)))))) x.denied
  | _ => Item.bit (formulaGates p) (Read.const (decide (false = x.denied)))

def dataTest (x : Fixed p) (e : Access p) : Scan p U C d :=
  Item.leaf (formulaGates p) (src.add ((Counter.const (Rank.position x.data)).add
    ((Counter.const (Fintype.card (Source.Adaptive.Readout.Data p))).mul (readAddress a sz index x e))))

def accessTests (x : Fixed p) (e : Access p) : Scan p U C d :=
  let g := formulaGates p
  let ports := portCount a sz d
  let cuts := cutCount (C:=C) a d
  let cursors := cursorCount a sz d
  let width := Fintype.card (Option (Source.Adaptive.Readout.Tag p))
  let cursor := Item.leaf (zero:=missing p) g
    (src.add (ports.add (cuts.add (readCursor sz index))))
  let pin {f} (pos : Counter (packetInput p U C true) d f) : Scan p U C d :=
    Item.leaf g (src.add (ports.add (cuts.add (cursors.add pos))))
  let before := pin ((((Counter.const 2).mul bound).add (Counter.const 2)).mul (Counter.const width))
  let first := pin (Counter.const (Rank.position x.tags.1 + width*0))
  let second := pin (Counter.const (Rank.position x.tags.2 + width*1))
  Item.both g cursor (Item.both g (eqTest before x.zero)
    (Item.both g first (Item.both g second (Item.both g (numberTest a sz src index bound x e)
      (Item.both g (refusalTest a sz src index bound x e) (dataTest a sz src index x e))))))

def scanGuard (op : Source.Opcode p) : Scan p U C d :=
  Item.bind (readFixed a sz index) (fun x => accessTests a sz src index bound x (access op x))


variable (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (z : Key p (W n) (U n) (C n)) (h : k n v r = Rank.position z) (e : Access p)

include h in
theorem numberTest_eq :
    (numberTest a sz src index bound (fixed z) e).val n v r =
      plan p (Device.consecutive (s n v r))
        (countGuard (k:=m n v r) z.2.2.2.1 (Access.command (w:=W n) z.1.user e)) := by
  cases e <;> simp only [numberTest,Item.leaf,Item.bit,Item.ofScan,h,keyUser_eq,keySlot_eq,
    Access.command,countGuard,plan,Device.consecutive,rank_number]
  all_goals simp only [fixed]; cases z.2.2.2.1 <;> simp

include h in
theorem refusalTest_eq :
    (refusalTest a sz src index bound (fixed z) e).val n v r =
      plan p (Device.consecutive (s n v r))
        (denyGuard (c:=C n) (k:=m n v r) z.2.2.2.2.1 (Access.command (w:=W n) z.1.user e)) := by
  cases e <;> try rfl
  simp only [refusalTest,eqTest,Item.lut,Item.leaf,Item.bit,Item.ofScan,h,keyUser_eq,
    Access.command,denyGuard,eqBit,plan,Device.consecutive,rank_refusal]
  rfl

include h in
theorem dataTest_eq (t : ℕ) :
    (dataTest a sz src index (fixed z) e).val n v r =
      plan p (Device.consecutive (s n v r))
        (.var (.port (.inl (address z.2.2.2.1 z.2.2.2.2.1 z.2.2.1.1
          (Access.command (w:=W n) z.1.user e),z.2.2.2.2.2))) :
          Source.Adaptive.Readout.Formula p (W n) (U n) (C n) t) := by
  simp only [dataTest,Item.leaf,Item.ofScan,h,keyUser_eq,keySlot_eq,address_position]
  rfl

include h in
theorem scanGuard_eq (op : Source.Opcode p) :
    (scanGuard a sz src index bound op).val n v r =
      plan p (Device.consecutive (s n v r)) (Source.Adaptive.Readout.guard (k:=m n v r) op z) := by
  rw [scanGuard,bind_val,h,keyFixed_eq,guard_access]
  unfold accessTests guardAt
  apply scanBoth
  · simp only [Item.leaf,Item.ofScan,h,keyCursor_eq]
    rfl
  apply scanBoth
  · simp only [eqTest,Item.lut,Item.leaf,Item.bit,Item.ofScan,eqBit,plan,Device.consecutive,
      rank_before,Fin.val_zero,add_zero]
    rfl
  apply scanBoth
  · rfl
  apply scanBoth
  · rfl
  apply scanBoth (numberTest_eq a sz src index bound n v r z h _)
  exact scanBoth (refusalTest_eq a sz src index bound n v r z h _)
    (dataTest_eq a sz src index n v r z h _ _)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
