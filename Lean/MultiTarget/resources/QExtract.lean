import QCompare
import UniformExtract

/-! Re-encrypt each row of a fixed-length sparse scan. Every slot, even a
padding slot, uses the same forward and reverse gates. The representative
public key and the comparison data are supplied as live registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.QExtract
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open RowCheck (SlotRow unpack tags tagWidth compareLive compareLive_eq)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c a : ℕ}

/-- q prices one public generator request. Two additional shared expansion
calls load and erase the response. -/
def price (p : Profile) (q : ℕ) := 2 + 2*compareGates p q + (8*tagWidth p+1)

structure SlotResult (p : Profile) where
  hit : Bool
  body : Bool
  tag : Bits (tagWidth p)
  response : Bits (rowBits p)
  work : ℕ

def toggle (base : Ietf.Primitives) (T : Table p)
    (pk : Pub p) (d : Field p) (ct : Body p) (s : Salt p) (q : ℕ)
    (o : Option (SlotRow p)) (b : Bool) : SlotResult p :=
  let x := unpack p o
  let ans := Shared.read T (.inr x.2.2)
  let raw := (Shared.Program.buffer ans).2
  let hit := compareRow base pk x.2.1 raw ct false
  let m := compareLive (tags p x.1) (tags p (true,true,d,s)) hit b
  let cleared := compareRow base pk x.2.1 raw ct hit
  let rest := QROM.wordXor (publicCode p ans) (publicCode p (Shared.read T (.inr x.2.2)))
  ⟨m.1,cleared,m.2.1,rest,1+compareGates p q+m.2.2.2+compareGates p q+1⟩

variable (base : Ietf.Primitives) (T : Table p) (pk : Pub p)
    (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p))
    (i : Fin u) (ct : Body p) (s : Salt p)
    (key : ∀ m r, V.enc (V.pk i) m r = (pke p (primitives p base T)).encrypt pk m r)

include key in
private theorem tag_action (o : Option (SlotRow p)) :
    let x := unpack p o
    (decide (ct = (pke p (primitives p base T)).encrypt pk x.2.1 x.2.2) &&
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
        rw [key]
        simp [eq_comm,and_comm]
      · simp [h]

include key in
theorem toggle_exact (q : ℕ) (o : Option (SlotRow p)) (b : Bool) :
    toggle base T pk (V.pk i) ct s q o b =
      ⟨b ^^ SparseDB.checkRow (SparseDB.matchRow V i ct s) o,false,PortGate.blank _,
        PortGate.blank _,price p q⟩ := by
  have ans (x : Shared.Answer p) : QROM.wordXor (publicCode p x) (publicCode p x) =
      PortGate.blank _ := by funext j; simp [QROM.wordXor,PortGate.blank]
  unfold toggle
  dsimp only
  rw [compareLive_eq,ans]
  have row (k : Seed p) : (Shared.Program.buffer (Shared.read T (.inr k))).2 = T .enc k := rfl
  simp only [row,compareRow_eq,Bool.false_xor,Bool.xor_self]
  congr 1
  · apply congrArg (fun a => b ^^ a)
    have he := tag_action base T pk V i ct s key o
    dsimp only at he
    rw [Bool.eq_iff_iff] at he ⊢
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using he
  · unfold price
    ring

/-- The second bit at this slot starts at zero. A CNOT and a Toffoli
compute the first-match flag. After copying the address, one more CNOT
changes it into the prefix passed to the next row. -/
def firstFlag (old hit : Bool) := hit ^^ (old && hit)

theorem flag_eq (old hit : Bool) :
    firstFlag old hit = (hit && !old) ∧
    (firstFlag old hit ^^ old) = (old || hit) ∧
    ((firstFlag old hit ^^ old) ^^ old ^^ (old && hit) ^^ hit) = false := by
  cases old <;> cases hit <;> decide

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a)

def extract (q : ℕ) (digest : Field p) : ℕ → List (SlotRow p) → Bool → (Val a → Bool) →
    SparseDB.Result a
  | 0,_,_,dest => ⟨dest,[],0⟩
  | m+1,rs,prior,dest =>
    let z := toggle base T pk digest ct s q rs.head? false
    let flag := firstFlag prior z.hit
    let next := flag ^^ prior
    let dst := fun j => dest j ^^ (flag && value cx.encode (rs.head?.map Prod.fst) j)
    let r := extract q digest m rs.tail next dst
    let tmp := next ^^ prior ^^ (prior && z.hit) ^^ z.hit
    let y := toggle base T pk digest ct s q rs.head? z.hit
    ⟨r.answer,(y.hit,tmp) :: r.scratch,z.work+3+(a+1)+r.work+3+y.work⟩

include key in
/-- The same two slot flags suffice for the reversible first-match update.
The generic scan has one prefix operation in each direction. Charge two
extra gates per direction for the explicit control sequence above. -/
theorem extract_eq (q m : ℕ) (rs : List (SlotRow p)) (prior : Bool) (dest : Val a → Bool) :
    extract base T pk ct s cx q (V.pk i) m rs prior dest =
      SparseDB.sweep cx (SparseDB.matchRow V i ct s) (price p q+2) m rs prior dest := by
  induction m generalizing rs prior dest with
  | zero => rfl
  | succ m ih =>
    simp only [extract,toggle_exact base T pk V i ct s key,Bool.false_xor,SparseDB.sweep,ih]
    generalize SparseDB.checkRow (SparseDB.matchRow V i ct s) rs.head? = hit
    rw [(flag_eq prior hit).2.2,(flag_eq prior hit).2.1,(flag_eq prior hit).1]
    simp only [Bool.xor_self]
    congr 1
    unfold SparseDB.copyRow
    omega

def work (p : Profile) (a n q : ℕ) := (n+2)*(2*price p q+a+7)

include key in
theorem first (q : ℕ) {Z : Type} [Fintype Z] (z : Z) (n : ℕ)
    (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ n+2)
    (dest : Val a → Bool) :
    let rs := (QuantumSparseStorage.encode db).val
    let y := extract base T pk ct s cx q (V.pk i) (n+2) rs false dest
    y.answer = (fun j => dest j ^^ value cx.encode (Transport.select V i ct s (z,db)) j) ∧
    y.scratch = List.replicate (n+2) (false,false) ∧
    y.work = work p a n q := by
  intro rs y
  unfold y rs
  rw [extract_eq base T pk V i ct s key cx]
  have eq : work p a n q = (n+2)*(2*(price p q+2)+a+3) := by unfold work; ring
  rw [eq]
  refine ⟨?_, SparseDB.sweep_cost ..⟩
  rw [SparseDB.sweep_answer _ _ _ _ _ cap, SparseDB.select_eq V i ct s z db]
  simp

include key in
theorem first_inv (q : ℕ) (n : ℕ) (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ n+2) (dest : Val a → Bool) :
    let rs := (QuantumSparseStorage.encode db).val
    let f := fun w => (extract base T pk ct s cx q (V.pk i) (n+2) rs false w).answer
    f (f dest) = dest := by
  intro rs f
  unfold f
  rw [extract_eq base T pk V i ct s key cx,extract_eq base T pk V i ct s key cx]
  exact SparseDB.sweep_twice _ _ _ n _ cap dest

/-- Reuse the comparator and the tagged port for all slots. Reserve the
two flag wires per slot, a body-match wire and the initial prefix zero.
The tag allowance includes both operands and the equality ladder. -/
def scratch (p : Profile) (n : ℕ) :=
  2*(n+2) + 2 + 3*tagWidth p + (keyBits p+rowBits p) + compareScratch p

/-- Include the sparse table and XOR destination. The representative key
and the public ciphertext are input wires. -/
def bits (p : Profile) (a n : ℕ) :=
  (n+2)*(a+8*p.seedSEBytes+2) + (a+1) + scratch p n

theorem space (p : Profile) (a n : ℕ) :
    Fintype.card (TableBits (n+2) a (8*p.seedSEBytes)) + Fintype.card (Val a) +
      (2*(n+2)+2+3*tagWidth p+keyBits p+rowBits p+compareScratch p) = bits p a n := by
  simp only [TableBits,Slot,Val,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_fin,bits,scratch]
  ring

open Simulation

theorem price_poly (p : Profile) {q : ℕ → ℕ} (hq : Poly q) :
    Poly (fun n => price p (q n)) := by
  have load := (((((Poly.const (genGates p)).add ((Poly.const (genCalls p)).mul hq)).add
    (Poly.const (2*noiseGates p 8 p.n))).add (Poly.const (noiseGates p 8 8))).add
      (Poly.const (encodeGates p)))
  have enc := ((Poly.const 2).mul load).add (Poly.const (matrixGates p.d p.n))
  have cmp := ((Poly.const 2).mul enc).add (Poly.const (sameGates p))
  exact ((Poly.const 2).add ((Poly.const 2).mul cmp)).add (Poly.const (8*tagWidth p+1))

theorem polynomial (p : Profile) {a n q : ℕ → ℕ}
    (ha : Poly a) (hn : Poly n) (hq : Poly q) :
    Poly (fun j => work p (a j) (n j) (q j)) ∧ Poly (fun j => bits p (a j) (n j)) := by
  have rows := hn.add (Poly.const 2)
  have tmp := (((((Poly.const 2).mul rows).add (Poly.const 2)).add
      (Poly.const (3*tagWidth p))).add (Poly.const (keyBits p+rowBits p))).add
        (Poly.const (compareScratch p))
  exact ⟨rows.mul ((((Poly.const 2).mul (price_poly p hq)).add ha).add (Poly.const 7)),
    ((rows.mul ((ha.add (Poly.const (8*p.seedSEBytes))).add (Poly.const 2))).add
      (ha.add (Poly.const 1))).add tmp⟩

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic.QExtract
