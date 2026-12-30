import UniformRow
import SparseExtract

/-! Specialize the sparse extraction scan to the body comparator. The
request inputs include the actual representative key for this digest.
The caller must supply that key, including on duplicate digests. -/
namespace Frodo.Security.SeedOnly.UniformGate.RowCheck
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
section Lookup
attribute [local instance 2000] Classical.typeDecidableEq
variable {p : Profile} {u c a : ℕ}

abbrev SlotRow (p : Profile) := QuantumSparseStorage.Row (Derive p) (Seed p)
abbrev TagData (p : Profile) := Bool × Bool × Field p × Salt p

def tagWidth (p : Profile) := 1+(1+(8*p.secBytes+8*p.saltBytes))

def boolBit : Bool ↪ Bits 1 := ⟨wire,fun _ _ h => congrFun h 0⟩

def tags (p : Profile) : TagData p ↪ Bits (tagWidth p) :=
  pair boolBit (pair boolBit (pair (bytes _) (bytes _)))

/-- The padding row is read too. Its false occupancy flag suppresses
the answer even if its dummy data match the request. -/
def unpack (p : Profile) : Option (SlotRow p) → TagData p × Field p × Seed p
  | none => ((false,false,Vector.replicate _ 0,Vector.replicate _ 0),
      Vector.replicate _ 0,Vector.replicate _ 0)
  | some (x,none) => ((true,false,x.1,x.2.2),x.2.1,Vector.replicate _ 0)
  | some (x,some r) => ((true,true,x.1,x.2.2),x.2.1,r)

structure SlotResult (p : Profile) where
  hit : Bool
  body : Bool
  enable : Bool
  scratch : Bits (headWidth p)
  tag : Bits (tagWidth p)
  response : Bits (rowBits p)
  work : ℕ

def compareLive {n : ℕ} (x y : Bits n) (en b : Bool) :=
  let diff := QROM.wordXor x y
  let z := PortGate.ladder _ diff (PortGate.blank _) en b (PortGate.blank _)
  (z.1,z.2.1,QROM.wordXor diff y,n+z.2.2+n)

theorem compareLive_eq {n : ℕ} (x y : Bits n) (en b : Bool) :
    compareLive x y en b = (b ^^ (en && decide (x=y)),PortGate.blank _,x,8*n+1) := by
  have h : QROM.wordXor x y = PortGate.blank _ ↔ x=y := by
    constructor
    · intro e
      funext i
      have h := congrFun e i
      simp only [QROM.wordXor,PortGate.blank] at h
      cases hx : x i <;> cases hy : y i <;> simp_all
    · rintro rfl
      funext i
      simp [QROM.wordXor,PortGate.blank]
  simp only [compareLive,PortGate.ladder_clean,QROM.wordXor_cancel,decide_eq_decide.mpr h]
  congr 3
  ring

def price (p : Profile) (base : Ietf.Primitives) :=
  2 + 2 * fee (headWidth p) (rows p base).length + (8*tagWidth p+1)

def toggle (base : Ietf.Primitives) (T : Table p)
    (pk : Pub p) (d : Field p) (ct : Body p) (s : Salt p)
    (o : Option (SlotRow p)) (b : Bool) : SlotResult p :=
  let x := unpack p o
  let h := filled T pk x.2.1 x.2.2 ct
  let bank := (rows p base).map (encoding p)
  let j := measure bank (encoding p h,wire false) false (PortGate.blank _)
  let m := compareLive (tags p x.1) (tags p (true,true,d,s)) (j.1.2 0) b
  let k := measure bank j.1 j.2.1 j.2.2.1
  let ans := QROM.wordXor h.2.1 (publicCode p (Shared.read T (.inr x.2.2)))
  ⟨m.1,k.1.2 0,k.2.1,k.2.2.1,m.2.1,ans,1+j.2.2.2+m.2.2.2+k.2.2.2+1⟩

variable (base : Ietf.Primitives) (T : Table p) (pk : Pub p)
    (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p))
    (i : Fin u) (ct : Body p) (s : Salt p)
    (key : ∀ m r, V.enc (V.pk i) m r = (pke p (primitives p base T)).encrypt pk m r)

include key in
private theorem tag_action (o : Option (SlotRow p)) :
    let x := unpack p o
    (decide (filled T pk x.2.1 x.2.2 ct ∈ rows p base) &&
      decide (tags p x.1 = tags p (true,true,V.pk i,s))) =
      SparseDB.checkRow (SparseDB.matchRow V i ct s) o := by
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,(tags p).injective.eq_iff]
  cases o with
  | none => simp [x,unpack,SparseDB.checkRow]
  | some r =>
    obtain ⟨⟨d,m,t⟩,r⟩ := r
    cases r with
    | none => simp [x,unpack,SparseDB.checkRow]
    | some r =>
      simp only [x,unpack,SparseDB.checkRow,Option.elim,SparseDB.matchRow,
        Prod.mk.injEq,decide_eq_true_eq,true_and]
      by_cases h : d = V.pk i
      · subst d
        rw [key,rows_match]
        simp [eq_comm,and_comm]
      · simp [h]

include key in
theorem toggle_exact (o : Option (SlotRow p)) (b : Bool) :
    toggle base T pk (V.pk i) ct s o b =
      ⟨b ^^ SparseDB.checkRow (SparseDB.matchRow V i ct s) o,false,false,PortGate.blank _,
        PortGate.blank _,PortGate.blank _,price p base⟩ := by
  have ans (r : Seed p) :
      QROM.wordXor (publicCode p (Shared.read T (.inr r))) (publicCode p (Shared.read T (.inr r))) =
      PortGate.blank _ := by funext j; simp [QROM.wordXor,PortGate.blank]
  unfold toggle
  dsimp only
  rw [measure_clean _ _ (rows_distinct ..)]
  dsimp only
  rw [measure_clean _ _ (rows_distinct ..),compareLive_eq]
  simp only [wire,Bool.false_xor,Bool.xor_self]
  congr 1
  · apply congrArg (fun a => b ^^ a)
    have he := tag_action base T pk V i ct s key o
    dsimp only at he
    rw [Bool.eq_iff_iff] at he ⊢
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using he
  · exact ans _
  · unfold price
    ring

variable [LinearOrder (Derive p)]
    (cx : Address (Derive p) a)

/-- A second invocation of the row circuit erases the hit. Both execute
even in padding slots and after finding a match. -/
def extract (digest : Field p) : ℕ → List (SlotRow p) → Bool → (Val a → Bool) → SparseDB.Result a
  | 0,_,_,dest => ⟨dest,[],0⟩
  | m+1,rs,prior,dest =>
    let z := toggle base T pk digest ct s rs.head? false
    let next := prior || z.hit
    let r := extract digest m rs.tail next (SparseDB.copyRow cx rs.head? z.hit prior dest)
    let y := toggle base T pk digest ct s rs.head? z.hit
    ⟨r.answer,(y.hit,next ^^ (prior || z.hit)) :: r.scratch,
      z.work+1+(a+1)+r.work+1+y.work⟩

include key in
theorem extract_eq (m : ℕ) (rs : List (SlotRow p)) (prior : Bool) (dest : Val a → Bool) :
    extract base T pk ct s cx (V.pk i) m rs prior dest =
      SparseDB.sweep cx (SparseDB.matchRow V i ct s) (price p base) m rs prior dest := by
  induction m generalizing rs prior dest with
  | zero => rfl
  | succ m ih =>
    simp only [extract,toggle_exact base T pk V i ct s key, Bool.false_xor, ih,
      SparseDB.sweep]

include key in
theorem first {Z : Type} [Fintype Z] (z : Z) (q : ℕ)
    (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ q+2)
    (dest : Val a → Bool) :
    let rs := (QuantumSparseStorage.encode db).val
    let y := extract base T pk ct s cx (V.pk i) (q+2) rs false dest
    y.answer = (fun j => dest j ^^ value cx.encode (Transport.select V i ct s (z,db)) j) ∧
    y.scratch = List.replicate (q+2) (false,false) ∧
    y.work = SparseDB.extractWork q a (price p base) := by
  intro rs y
  unfold y rs
  rw [extract_eq base T pk V i ct s key cx]
  refine ⟨?_, SparseDB.sweep_cost ..⟩
  rw [SparseDB.sweep_answer _ _ _ _ _ cap, SparseDB.select_eq V i ct s z db]
  simp

def maxPrice (p : Profile) := 2 + 2 * gateBound p + (8*tagWidth p+1)

theorem price_le (p : Profile) (base : Ietf.Primitives) : price p base ≤ maxPrice p :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (fee_bound p base)) _) _

theorem first_poly (p : Profile) (prim : ℕ → Ietf.Primitives) (a : ℕ)
    {q : ℕ → ℕ} (hq : Simulation.Poly q) :
    Simulation.Poly (fun n => SparseDB.extractWork (q n) a (price p (prim n))) := by
  have h := (hq.add (Simulation.Poly.const 2)).mul (Simulation.Poly.const (2*maxPrice p+a+3))
  refine h.of_le fun n => Nat.mul_le_mul_left _ ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (price_le p (prim n))) _) _

end Lookup

/-- The literal bank and lookup workspace are reused at every position.
The extra three tag banks are the requested tags, the slot tags and
the equality ladder. The slot bank itself includes the two presence bits. -/
def scanBits (p : Profile) (a q : ℕ) :=
  (q+2)*(a+8*p.seedSEBytes+2) + 2*(q+2) + (a+1) + 3*tagWidth p +
    liveBits p + literalBits p

private theorem slot_count (a b q : ℕ) :
    Fintype.card (TableBits (q+2) a b) = (q+2)*(a+b+2) := by
  simp only [TableBits,Slot,Val,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_fin]
  ring

set_option maxHeartbeats 110000 in
theorem scan_space (p : Profile) (base : Ietf.Primitives) (a q : ℕ) :
    Fintype.card (TableBits (q+2) a (8*p.seedSEBytes)) +
      2*(q+2) + (a+1) + 3*tagWidth p +
      (Rewind.Storage.bits (Reg p) + (headWidth p+1)) +
      ((rows p base).map (encoding p)).length * headWidth p ≤ scanBits p a q := by
  unfold scanBits
  rw [slot_count]
  have h := space_bound p base
  exact Nat.add_le_add (Nat.add_le_add_left h.2
    ((q+2)*(a+8*p.seedSEBytes+2) + 2*(q+2) + (a+1) + 3*tagWidth p)) h.1

theorem scan_poly (p : Profile) (a : ℕ) {q : ℕ → ℕ} (hq : Simulation.Poly q) :
    Simulation.Poly (fun n => scanBits p a (q n)) := by
  have m := hq.add (Simulation.Poly.const 2)
  exact (((((m.mul (Simulation.Poly.const _)).add ((Simulation.Poly.const 2).mul m)).add
    (Simulation.Poly.const _)).add (Simulation.Poly.const _)).add (Simulation.Poly.const _)).add
    (Simulation.Poly.const _)

end
end Frodo.Security.SeedOnly.UniformGate.RowCheck
