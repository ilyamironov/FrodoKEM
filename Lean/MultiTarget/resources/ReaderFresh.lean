import ReaderGuardKey
import ReaderGuardFold
import ReaderInitial

/-! Under a challenge, update the count bank of the addressed user and
the refusal bit for that user and ciphertext. The other bank entries,
including the final threshold bit, are copied from the previous row. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 11000
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {w u c d : ℕ} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  {s k m j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
  (src : Counter (packetInput p U C true) d s)
  (index : Counter (packetInput p U C true) d k)
  (bound : Counter (packetInput p U C true) d m)
  (dst : Counter (packetInput p U C true) d j)

def FreshArea {b : ℕ} : Cell p w u c b → Prop
  | .last | .number _ _ | .refusal _ _ => True
  | _ => False

namespace Fresh

def move (p : Profile) := 2*Fintype.card (Option (Source.Adaptive.Readout.Tag p))+1

theorem copy_last (p : Profile) (w u c b : ℕ) :
    Rank.position (Cell.last : Cell p w u c b) + move p =
    Rank.position (Cell.last : Cell p w u c (b+1)) := by
  simp only [rank_last,move,Nat.mul_add,Nat.add_mul]
  omega

theorem copy_number (p : Profile) (w b : ℕ) (i : Fin u) (y : Option (Fin c)) :
    Rank.position (Cell.number (p:=p) (w:=w) (k:=b) i y) + move p =
    Rank.position (Cell.number (p:=p) (w:=w) (k:=b+1) i y) := by
  simp only [rank_number,move,Nat.mul_add,Nat.add_mul]
  omega

theorem copy_refusal (w c b : ℕ) (i : Fin u) (x : Source.Cipher p) :
    Rank.position (Cell.refusal (w:=w) (c:=c) (k:=b) i x) + move p =
    Rank.position (Cell.refusal (w:=w) (c:=c) (k:=b+1) i x) := by
  simp only [rank_refusal,move,Nat.mul_add,Nat.add_mul]
  omega

def lastPos (w u c b : ℕ) (p : Profile) := Rank.position (Cell.last : Cell p w u c b)

def lastAt : Counter (packetInput p U C true) d (fun n x r =>
    lastPos (W n) (U n) (C n) (m n x r) p) :=
  let T := (((Counter.const 2).mul bound).add (Counter.const 2)).mul
    (Counter.const (Fintype.card (Option (Source.Adaptive.Readout.Tag p))))
  ((portCount a sz d).add ((cutCount a d).add
    ((cursorCount a sz d).add (T.add (bound.add (Counter.const 1)))))).congr
      (by intros;rw [lastPos,rank_last,add_zero])

def after (c i : ℕ) := if i-1+1 < c then i-1+1+1 else 0

theorem after_eq [NeZero c] (i : Option (Fin c)) :
    after c (Rank.position i) = Rank.position (nextCount c (i.getD 0).val) := by
  have e : Rank.position i-1 = (i.getD 0).val := by
    cases i <;> simp
  by_cases h : (i.getD 0).val + 1 < c
  · rw [after,e,ite_eq_left h,nextCount,dite_eq_left h]
    rfl
  · rw [after,e,ite_eq_right h,nextCount,dite_eq_right h]
    rfl

def afterAt : Counter (packetInput p U C true) d (fun n x r =>
    after (C n) (keySlot p (C n) (k n x r))) :=
  let one := Counter.const (input:=packetInput p U C true) (d:=d) 1
  let inc := ((readSlot sz index).sub one).add one
  ((Read.lt inc (caps sz d p)).chooseCounter (inc.add one) (Counter.const 0)).congr
    (by intros; simp only [after,decide_eq_true_eq])

theorem number_eq (w b : ℕ) (p : Profile) (i : Fin u) (y : Option (Fin c)) :
    Rank.position (Cell.number (p:=p) (w:=w) (k:=b) i y) =
      lastPos w u c b p + 1 + (Rank.position y+(c+1)*i.val) := by
  rw [rank_number,lastPos,rank_last]
  omega

theorem refusal_eq (w c b : ℕ) (i : Fin u) (x : Source.Cipher p) :
    Rank.position (Cell.refusal (w:=w) (c:=c) (k:=b) i x) =
      lastPos w u c b p + 1 + u*(c+1) + (Rank.position x+Fintype.card (Source.Cipher p)*i.val) := by
  rw [rank_refusal,lastPos,rank_last]
  omega

theorem compare_refusal (i i' : Fin u) (x y : Source.Cipher p) :
    decide (Rank.position x+Fintype.card (Source.Cipher p)*i.val =
      Rank.position y+Fintype.card (Source.Cipher p)*i'.val) =
      decide ((i,x.1,x.2) = (i',y.1,y.2)) := by
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact Init.same_position (i,x) (i',y))

end Fresh

open Fresh

def scanFresh (ct : Option (Source.Cipher p)) : Scan p U C d :=
  let g := formulaGates p
  let prev : Scan p U C d := .leaf g (src.add (dst.add (Counter.const (move p))))
  match ct with
  | none => prev
  | some y =>
    let user := readUser a sz index
    let start := (lastAt a sz bound).add (Counter.const 1)
    let radix := (caps sz d p).add (Counter.const 1)
    let table := (users sz d p).mul radix
    let pos := dst.sub start
    let sought := (Counter.const (Rank.position y)).add
      ((Counter.const (Fintype.card (Source.Cipher p))).mul user)
    let fresh := Read.same sought (pos.sub table)
    let hit := Read.same (afterAt sz index) (pos.mod radix)
    .choose (Read.lt dst start) prev
      (.choose (Read.lt pos table)
        (.choose (Read.same (pos.div radix) user) (.bit g hit) prev)
        (.either g (.bit g fresh) prev))

theorem scanFresh_eq [∀ i, NeZero (C i)] (ct : Option (Source.Cipher p)) (n : ℕ)
    (v : Packet p (U n) (C n)) (r : List ℕ) (z : Key p (W n) (U n) (C n))
    (h : k n v r = Rank.position z) (t : Source.Cursors p (W n) (U n)) (shift : Fin 3)
    (probe : Bool) (i : Cell p (W n) (U n) (C n) (m n v r)) (e : j n v r = Rank.position i)
    (late : FreshArea i) :
    (scanFresh a sz src index bound dst ct).val n v r = plan p (Device.consecutive (s n v r))
      (Source.Adaptive.Readout.write t shift probe (ct.map fun y => ((z.1.user,z.2.2.2.1.getD 0),y)) i) := by
  cases i with
  | last =>
    have small : Rank.position (Cell.last : Cell p (W n) (U n) (C n) (m n v r)) <
        lastPos (W n) (U n) (C n) (m n v r) p + 1 := Nat.lt_succ_self _
    cases ct <;>
      simp only [scanFresh,Item.leaf,Item.choose,Item.ofScan,e,copy_last,
        decide_eq_true_eq,ite_eq_left small] <;> rfl
  | number i y =>
    have small : Rank.position y < C n+1 := by
      simpa only [Fintype.card_option,Fintype.card_fin] using Rank.position_lt y
    have bound' : Rank.position y + (C n+1)*i.val < U n*(C n+1) := by
      have hi := Nat.mul_le_mul_left (C n+1) i.isLt
      rw [Nat.mul_succ] at hi
      rw [Nat.mul_comm (U n)]
      omega
    cases ct with
    | none =>
      simp only [scanFresh,Item.leaf,Item.ofScan,e,copy_number]
      rfl
    | some ct =>
      simp only [scanFresh,Item.leaf,Item.bit,Item.choose,Item.ofScan,h,e,copy_number,
        keyUser_eq,keySlot_eq,after_eq,decide_eq_true_eq,Option.map_some,
        Source.Adaptive.Readout.write]
      rw [number_eq (b:=m n v r),ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left,ite_eq_left bound',Nat.add_mul_div_left _ _ (by omega : 0 < C n+1),
        Nat.div_eq_of_lt small,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
      simp only [Fin.val_inj,Init.same_position]
      split <;> rfl
  | refusal i y =>
    cases ct with
    | none =>
      simp only [scanFresh,Item.leaf,Item.ofScan,e,copy_refusal]
      rfl
    | some ct =>
      simp only [scanFresh,Item.leaf,Item.bit,Item.either,Item.lut,Item.choose,Item.ofScan,
        h,e,copy_refusal,keyUser_eq,decide_eq_true_eq,Option.map_some,Source.Adaptive.Readout.write]
      rw [refusal_eq (b:=m n v r),Nat.add_assoc (_+1) (U n*(C n+1)),
        ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
        ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
        compare_refusal]
      rfl
  | _ => contradiction

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
