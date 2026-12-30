import IndexKeys
import LazyJoint

/-! A fixed-width binary index for each user and each ciphertext.
The derivation parser reads at most the profile's address width and
one end marker, even on an arbitrarily long malformed request. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Frodo Figure5Profile Figure5Wire
open Frodo.KEM (Profile)
open private Figure5Wire.read_len from SecurityProofs.Figure5.Wire

set_option maxHeartbeats 400000
set_option maxRecDepth 6500
noncomputable section

def userCode {u : ℕ} (i : Fin u) : Bits :=
  List.ofFn fun j : Fin (Nat.clog 2 u) => i.val.testBit j.val

@[simp] theorem userCode_length {u : ℕ} (i : Fin u) :
    (userCode i).length = Nat.clog 2 u := by simp [userCode]

theorem userCode_inj (u : ℕ) : Function.Injective (userCode (u:=u)) := by
  intro i k h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < Nat.clog 2 u
  · have e := congrArg (fun xs => xs[j]?) h
    simpa [userCode,hj] using e
  · have he := (Nat.le_pow_clog (b:=2) (by decide) u).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le he),
      Nat.testBit_lt_two_pow (k.isLt.trans_le he)]

def cipherCode (p : Profile) {u : ℕ} (i : Fin u) (ct : Body p × Salt p) : Bits :=
  userCode i ++ (fields p).body ct.1 ++ field ct.2

def bodyWidth (p : Profile) := 8*(p.packedBytes 8 p.n + p.packedBytes 8 8)

theorem cipherCode_length (p : Profile) {u : ℕ} (i : Fin u) (ct : Body p × Salt p) :
    (cipherCode p i ct).length = Nat.clog 2 u + bodyWidth p + 8*p.saltBytes := by
  have body : ((fields p).body ct.1).length = bodyWidth p := field_length _
  simp only [cipherCode,List.length_append,userCode_length,body,field_length]

theorem cipherCode_inj (p : Profile) (u : ℕ) :
    Function.Injective (fun z : Fin u × Body p × Salt p => cipherCode p z.1 z.2) := by
  intro x y h
  unfold cipherCode at h
  obtain ⟨front,hs⟩ := List.append_inj' h (by simp)
  obtain ⟨hu,hc⟩ := List.append_inj front (by simp)
  exact Prod.ext (userCode_inj u hu) (Prod.ext (body_field_inj p hc) (field_inj _ hs))

/-- Take exactly n bits or detect the first premature end. Each unit
reads an input bit into the field buffer or detects an absent bit. -/
def cutField : ℕ → Bits → Option (Bits × Bits) × ℕ
  | 0,x => (some ([],x),0)
  | _+1,[] => (none,1)
  | n+1,b::x =>
    let z := cutField n x
    (z.1.map (fun t => (b::t.1,t.2)),z.2+1)

theorem cutField_le (n : ℕ) (x : Bits) : (cutField n x).2 ≤ n := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    cases x with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons b x => exact Nat.succ_le_succ (ih x)

theorem cutField_spec (n : ℕ) (x y z : Bits) :
    (cutField n x).1 = some (y,z) ↔ y.length = n ∧ x = y ++ z := by
  induction n generalizing x y with
  | zero => cases y <;> simp [cutField]
  | succ n ih =>
    cases x with
    | nil => cases y <;> simp [cutField]
    | cons b x =>
      cases y with
      | nil => simp [cutField,Option.map_eq_some_iff]
      | cons a y =>
        simp only [cutField,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq,List.cons.injEq,
          List.length_cons,Nat.succ.injEq,List.cons_append]
        grind

def pull (n : ℕ) (x : Bits) : Option (Ietf.Bytes n × Bits) × ℕ :=
  let r := cutField (8*n) x
  (r.1.map (fun t => (⟨(readOctets n t.1).toArray,by simp⟩,t.2)),r.2)

theorem pull_spec (n : ℕ) (x : Bits) (v : Ietf.Bytes n) (z : Bits) :
    (pull n x).1 = some (v,z) ↔ x = field v ++ z := by
  simp only [pull,Option.map_eq_some_iff,Prod.exists,cutField_spec,Prod.mk.injEq]
  constructor
  · rintro ⟨y,z',⟨len,rfl⟩,hv,rfl⟩
    have he : decodeField n y = some v := by
      rw [decodeField,ite_eq_left len]
      exact congrArg some hv
    rw [(Figure5DecodeRow.decodeField_eq_some_iff ..).mp he]
  · rintro rfl
    have he := decode_field v
    rw [decodeField,ite_eq_left (field_length v)] at he
    exact ⟨field v,z,⟨field_length v,rfl⟩,Option.some.inj he,rfl⟩

/-- Separately count the raw input read head. The field buffers form
the octets in low-bit-first order. Only a one-bit end check touches
any data after the salt. -/
def parse (p : Profile) (x : Bits) : Option (Field p × Field p × Salt p) × ℕ :=
  let d := pull p.secBytes x
  let m := pull p.secBytes (d.1.elim [] Prod.snd)
  let s := pull p.saltBytes (m.1.elim [] Prod.snd)
  let value := do
    let first ← d.1
    let second ← m.1
    let last ← s.1
    if last.2.isEmpty then some (first.1,second.1,last.1) else none
  (value,d.2+m.2+s.2+1)

theorem parse_le (p : Profile) (x : Bits) :
    (parse p x).2 ≤ 8*p.secBytes + 8*p.secBytes + 8*p.saltBytes + 1 := by
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (cutField_le _ _) (cutField_le _ _)) (cutField_le _ _)) _

theorem parse_ok (p : Profile) (x : Bits) (d m : Field p) (s : Salt p) :
    (parse p x).1 = some (d,m,s) ↔ x = Figure5Public.addr (wire p) m s d := by
  change _ ↔ x = (field d ++ field m) ++ field s
  constructor
  · intro h
    dsimp only [parse] at h
    cases hd : (pull p.secBytes x).1 with
    | none => simp [hd] at h
    | some pair =>
      obtain ⟨d',r⟩ := pair
      simp only [hd,Option.elim] at h
      cases hm : (pull p.secBytes r).1 with
      | none => simp [hm] at h
      | some pair =>
        obtain ⟨m',t⟩ := pair
        simp only [hm] at h
        cases hs : (pull p.saltBytes t).1 with
        | none => simp [hs] at h
        | some pair =>
          obtain ⟨s',l⟩ := pair
          have e : l = [] ∧ d' = d ∧ m' = m ∧ s' = s := by
            cases l <;> simp [hs] at h ⊢
            exact h
          obtain ⟨rfl,rfl,rfl,rfl⟩ := e
          rw [(pull_spec ..).mp hd,(pull_spec ..).mp hm,(pull_spec ..).mp hs,List.append_nil,
            List.append_assoc]
  · rintro rfl
    have hd := (pull_spec _ _ d (field m ++ field s)).mpr rfl
    have hm := (pull_spec _ _ m (field s)).mpr rfl
    have hs := (pull_spec _ _ s []).mpr (List.append_nil _).symm
    simp only [parse,List.append_assoc,hd,Option.elim,hm,hs]
    rfl

def keys (p : Profile) (u : ℕ) : Keys u (Field p) (Field p) (Salt p) (Body p) where
  user := userCode
  digest := field
  cipher := cipherCode p
  split x := (parse p x).1
  user_inj := userCode_inj u
  digest_inj := field_inj _
  cipher_inj := cipherCode_inj p u
  userWidth := Nat.clog 2 u
  digestWidth := 8*p.secBytes
  cipherWidth := Nat.clog 2 u + bodyWidth p + 8*p.saltBytes
  user_len i := (userCode_length i).le
  digest_len d := (field_length d).le
  cipher_len i ct := (cipherCode_length p i ct).le
  splitWidth := 8*p.secBytes+8*p.secBytes+8*p.saltBytes
  split_len x d m s h := by
    rw [(parse_ok p x d m s).mp h]
    change ((field d ++ field m) ++ field s).length ≤ _
    simp only [List.length_append,field_length,le_refl]

theorem split_ok (p : Profile) (u : ℕ) (x : Bits) (d m : Field p) (s : Salt p) :
    (keys p u).split x = some (d,m,s) ↔ x = Figure5Public.addr (wire p) m s d :=
  parse_ok p x d m s

theorem split_decode (p : Profile) (u : ℕ) (x : Bits) :
    (keys p u).split x = Figure5DecodeRow.decode p x := by
  apply Option.ext
  rintro ⟨d,m,s⟩
  exact (split_ok p u x d m s).trans (Figure5DecodeRow.decode_eq_some_iff ..).symm

/-- The measured reader keeps the unread suffix as a pointer. Each
buffer bit costs one read and one write into a little-endian word.
A missing input bit is read as zero, as in Figure5Wire.readOctet. -/
def assemble : (n : ℕ) → Bits → BitVec n × Bits × ℕ
  | 0,x => (0,x,0)
  | n+1,x =>
    let z := assemble n x.tail
    (z.1 ++ BitVec.ofBool (x.head?.getD false),z.2.1,z.2.2+2)

theorem assemble_eq (n : ℕ) (x : Bits) :
    assemble n x = (Encoding.bitsLE n (fun i => (x[i]?).getD false),x.drop n,2*n) := by
  induction n generalizing x with
  | zero => simp [assemble,Encoding.bitsLE]
  | succ n ih =>
    cases x <;> simp [assemble,ih,Encoding.bitsLE,Nat.mul_succ]

/-- The list holds one byte per iteration, charged once for the write
and once more at conversion to the vector representation in readField. -/
def gather : ℕ → Bits → List UInt8 × ℕ
  | 0,_ => ([],0)
  | n+1,x =>
    let b := assemble 8 x
    let y := gather n b.2.1
    (UInt8.ofBitVec b.1 :: y.1,b.2.2+y.2+1)

theorem gather_eq (n : ℕ) (x : Bits) :
    gather n x = (readOctets n x,17*n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [gather,assemble_eq,ih,readOctets,readOctet,Prod.mk.injEq,true_and]
    omega

private def emitField (n : ℕ) (z : Option (Bits × Bits) × ℕ) : Option (Ietf.Bytes n × Bits) × ℕ :=
  let y := gather n (z.1.elim [] Prod.fst)
  let v : Ietf.Bytes n := ⟨y.1.toArray,by simp [y,gather_eq]⟩
  (z.1.map (fun t => (v,t.2)),z.2+y.2+n+1)

private def readField (n : ℕ) (x : Bits) := emitField n (cutField (8*n) x)

private theorem readField_eq (n : ℕ) (x : Bits) :
    readField n x = ((pull n x).1,(pull n x).2 + 17*n+n+1) := by
  unfold readField pull
  generalize cutField (8*n) x = z
  rcases z with ⟨ _ | ⟨b,r⟩,ticks⟩ <;> simp [emitField,gather_eq]

def parseMeasured (p : Profile) (x : Bits) : Option (Field p × Field p × Salt p) × ℕ :=
  let d := readField p.secBytes x
  let m := readField p.secBytes (d.1.elim [] Prod.snd)
  let s := readField p.saltBytes (m.1.elim [] Prod.snd)
  let value := do
    let first ← d.1
    let second ← m.1
    let last ← s.1
    if last.2.isEmpty then some (first.1,second.1,last.1) else none
  (value,d.2+m.2+s.2+1)

theorem parseMeasured_eq (p : Profile) (x : Bits) :
    parseMeasured p x = ((parse p x).1,(parse p x).2 + 18*(2*p.secBytes+p.saltBytes)+3) := by
  simp only [parseMeasured,readField_eq,parse,Prod.mk.injEq,true_and]
  omega

theorem split_cost (p : Profile) (u : ℕ) (x : Bits) :
    (parseMeasured p x).1 = (keys p u).split x ∧
      (parseMeasured p x).2 ≤ 4*(keys p u).splitWidth + 4 := by
  rw [parseMeasured_eq]
  refine ⟨rfl,?_⟩
  have := parse_le p x
  simp only [keys]
  omega

theorem addr_len (p : Profile) (u : ℕ) (d m : Field p) (s : Salt p) :
    (Figure5Public.addr (wire p) m s d).length ≤ (keys p u).splitWidth :=
  (keys p u).split_len _ _ _ _ ((split_ok p u _ d m s).mpr rfl)

theorem pk_len (p : Profile) (pk : Pub p) :
    ((wire p).pk pk).length ≤ 8*p.pkBytes :=
  (field_length (Ietf.publicBytes (AlgebraicIetf.publicTo p pk))).le

theorem final_len (p : Profile) (ct : Body p × Salt p) (v : Field p) :
    (Figure5Matching.encode (wire p) ct v).length ≤ bodyWidth p + 8*p.saltBytes + 8*p.secBytes := by
  have body : ((fields p).body ct.1).length = bodyWidth p := field_length _
  change (((fields p).body ct.1 ++ field ct.2) ++ field v).length ≤ _
  simp only [List.length_append,body,field_length,le_refl]

/-- A bit port exposes user identifiers in binary and octets low bit
first. Charge one bit read and one bit write per output position.
The suffix is linked directly to the result. -/
def writeBits : (n : ℕ) → (Fin n → Bool) → Bits → Bits × ℕ
  | 0,_,tail => (tail,0)
  | n+1,f,tail =>
    let r := writeBits n (fun i => f i.succ) tail
    (f 0 :: r.1,r.2+2)

theorem writeBits_eq (n : ℕ) (f : Fin n → Bool) (tail : Bits) :
    writeBits n f tail = (List.ofFn f ++ tail,2*n) := by
  induction n with
  | zero => simp [writeBits]
  | succ n ih => simp [writeBits,ih,List.ofFn_succ,Nat.mul_succ]

def writeBytes : List UInt8 → Bits → Bits × ℕ
  | [],tail => (tail,0)
  | b::bs,tail =>
    let r := writeBytes bs tail
    let w := writeBits 8 (fun i => b.toBitVec.getLsbD i) r.1
    (w.1,r.2+w.2)

theorem writeBytes_eq (bs : List UInt8) (tail : Bits) :
    writeBytes bs tail = (bits bs ++ tail,2*(8*bs.length)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBytes,ih,writeBits_eq,bits,List.flatMap_cons,octetBits,
      List.append_assoc,List.length_cons,Prod.mk.injEq,true_and]
    omega

def writeField {n : ℕ} (x : Ietf.Bytes n) := writeBytes (Ietf.octets x)

theorem writeField_eq {n : ℕ} (x : Ietf.Bytes n) (tail : Bits) :
    writeField x tail = (field x ++ tail,2*(8*n)) := by
  simp [writeField,writeBytes_eq,field,Ietf.octets]

def writeUser {u : ℕ} (i : Fin u) := writeBits (Nat.clog 2 u) (fun j => i.val.testBit j.val)

theorem user_cost (p : Profile) {u : ℕ} (i : Fin u) :
    writeUser i [] = ((keys p u).user i,2*(keys p u).userWidth) := by
  simp only [writeUser,writeBits_eq,List.append_nil]
  rfl

theorem digest_cost (p : Profile) (u : ℕ) (d : Field p) :
    writeField d [] = ((keys p u).digest d,2*(keys p u).digestWidth) := by
  simp only [writeField_eq,List.append_nil]
  rfl

/-- The replay index copies c₁ and c₂ from their serialized IETF
representations, without unpacking and repacking a matrix. -/
def writeCipher (p : Profile) {u : ℕ} (i : Fin u) (ct : Ietf.CipherBody p × Salt p) :=
  let s := writeField ct.2 []
  let y := writeField ct.1.c2 s.1
  let x := writeField ct.1.c1 y.1
  let z := writeUser i x.1
  (z.1,z.2+x.2+y.2+s.2)

theorem cipher_cost (p : Profile) {u : ℕ} (i : Fin u) (ct : Ietf.CipherBody p × Salt p) :
    writeCipher p i ct =
      ((keys p u).cipher i (AlgebraicIetf.bodyOf p ct.1,ct.2),2*(keys p u).cipherWidth) := by
  simp only [writeCipher,writeField_eq,writeUser,writeBits_eq,keys,cipherCode,userCode,fields,
    AlgebraicIetf.bodyTo_bodyOf,bodyWidth,List.append_nil,List.append_assoc,Prod.mk.injEq]
  constructor
  · simp [field,Ietf.octets,Vector.append]
  · omega

def writeAddr (p : Profile) (d m : Field p) (s : Salt p) :=
  let a := writeField s []
  let b := writeField m a.1
  let c := writeField d b.1
  (c.1,c.2+b.2+a.2)

theorem addr_cost (p : Profile) (u : ℕ) (d m : Field p) (s : Salt p) :
    writeAddr p d m s = (Figure5Public.addr (wire p) m s d,2*(keys p u).splitWidth) := by
  change _ = ((field d ++ field m) ++ field s,_)
  simp only [writeAddr,writeField_eq,keys,List.append_nil,List.append_assoc,
    Prod.mk.injEq,true_and]
  omega

def writePK (p : Profile) (pk : Ietf.Public p) :=
  let b := writeField pk.b []
  let a := writeField pk.seedA b.1
  (a.1,a.2+b.2)

theorem pk_cost (p : Profile) (pk : Ietf.Public p) :
    writePK p pk = ((wire p).pk (AlgebraicIetf.publicOf p pk),2*(8*p.pkBytes)) := by
  change _ = (field (Ietf.publicBytes (AlgebraicIetf.publicTo p (AlgebraicIetf.publicOf p pk))),_)
  simp only [writePK,writeField_eq,AlgebraicIetf.publicTo_publicOf,Prod.mk.injEq]
  constructor
  · simp [field,Ietf.publicBytes,Ietf.octets,Vector.append]
  · change _ = 2*(8*(16+p.packedBytes p.n 8))
    omega

def writeFinal (p : Profile) (ct : Ietf.CipherBody p × Salt p) (v : Field p) :=
  let t := writeField v []
  let s := writeField ct.2 t.1
  let y := writeField ct.1.c2 s.1
  let x := writeField ct.1.c1 y.1
  (x.1,x.2+y.2+s.2+t.2)

theorem final_cost (p : Profile) (ct : Ietf.CipherBody p × Salt p) (v : Field p) :
    writeFinal p ct v =
      (Figure5Matching.encode (wire p) (AlgebraicIetf.bodyOf p ct.1,ct.2) v,
        2*(bodyWidth p + 8*p.saltBytes + 8*p.secBytes)) := by
  change _ = ((((fields p).body (AlgebraicIetf.bodyOf p ct.1) ++ field ct.2) ++ field v),_)
  simp only [writeFinal,writeField_eq,fields,AlgebraicIetf.bodyTo_bodyOf,bodyWidth,Prod.mk.injEq]
  constructor
  · simp [field,Ietf.octets,Vector.append]
  · omega


end
end Frodo.Security.Figure5Matching.Resources.Indexed
