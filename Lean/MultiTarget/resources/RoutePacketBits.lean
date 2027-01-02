import ReaderPublic
import UniformSourceCost

/-! Direct public packet bit positions for a slot marker. An IETF matrix
uses big-endian packing, while octets on the input tape are read with
their low bit first. A cached public matrix already has bit coordinates. -/
namespace Frodo.Security.SeedOnly.UniformGate
open private Block Block.write key piece from UniformInput
namespace Free.Compact.Machine.Mark.Route.PacketBit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion Figure5Wire
open MatrixOracle (Packet serial)
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (segment matrix_eq matrixCode)
open private key_eq challenge_eq from ReaderPublic
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 7500
variable {p : Profile} {u c : ℕ}

private theorem right {xs ys : List Bool} {a : ℕ} (h : xs.length = a) (i : ℕ) :
    (xs ++ ys)[a+i]? = ys[i]? := by
  rw [List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left]

private theorem octet (xs : List UInt8) (i j : ℕ) (h : i < xs.length) (k : j < 8) :
    (Figure5Wire.bits xs)[8*i+j]? = some (xs[i].toBitVec.getLsbD j) := by
  induction xs generalizing i with
  | nil => exact absurd h (by simp)
  | cons x xs ih =>
    change (octetBits x ++ Figure5Wire.bits xs)[8*i+j]? = _
    have len : (octetBits x).length = 8 := List.length_ofFn
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by omega)]
      simp only [octetBits,List.getElem?_ofFn,dite_eq_left k,List.getElem_cons_zero]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.add_assoc,right len,List.getElem_cons_succ]
      exact ih i (by simpa using h)

private theorem fieldBit {n : ℕ} (x : Ietf.Bytes n) (i j : ℕ) (h : i < n) (k : j < 8) :
    (field x)[8*i+j]? = some (x[i].toBitVec.getLsbD j) := by
  rw [field,octet _ _ _ (by simp [Ietf.octets,h]) k]
  simp only [Ietf.octets,Array.getElem_toList,Vector.getElem_toArray]

private theorem append {n m : ℕ} (x : Ietf.Bytes n) (y : Ietf.Bytes m) :
    field (x.append y) = field x ++ field y := by
  simp [field,Ietf.octets,Vector.append]

def packedPos (p : Profile) {r c : ℕ} (i : Fin r) (j : Fin c) (k : Fin p.d) :=
  let s := (i.val*c+j.val)*p.d + (p.d-1-k.val)
  8*(s/8) + (7-s%8)

theorem packedBit {r c : ℕ} (m : Ietf.Matrix p.d r c) (i : Fin r) (j : Fin c) (k : Fin p.d) :
    packedPos p i j k < 8*p.packedBytes r c ∧
    (field (Ietf.Pack p m))[packedPos p i j k]? = some ((m i j).getLsbD k.val) := by
  let s := (i.val*c+j.val)*p.d + (p.d-1-k.val)
  have hs : s < r*c*p.d := Encoding.rowMajorIndex_lt
    (Encoding.rowMajorIndex_lt i.isLt j.isLt) (by omega)
  have hi : s/8 < p.packedBytes r c := by unfold Profile.packedBytes; omega
  change 8*(s/8)+(7-s%8) < _ ∧ (field _)[8*(s/8)+(7-s%8)]? = _
  refine ⟨by omega,?_⟩
  rw [fieldBit _ _ _ hi (by omega)]
  have round := congrArg (fun a : Ietf.Matrix p.d r c => (a i j).getLsbD k.val)
    (Ietf.unpack_pack p m)
  simp only [Ietf.unpack,Ietf.Unpack,Encoding.bit_bitsLE _ k.isLt] at round
  change (Ietf.byteAt (Ietf.Pack p m) (s/8)).toBitVec.getLsbD (7-s%8) = _ at round
  rw [Ietf.byteAt,dite_eq_left hi] at round
  exact congrArg some round

def keyPos (p : Profile) (i : Fin p.n) (j : Fin 8) (k : Fin p.d) :=
  8*16 + packedPos p i j k

theorem keyBit (z : Packet p u c) (v : Fin u) (i : Fin p.n) (j : Fin 8) (k : Fin p.d) :
    (serial true z)[v.val*(8*p.pkBytes) + keyPos p i j k]? =
      some ((BitVec.ofFin ((z.1.keys v).B i j)).getLsbD k) := by
  obtain ⟨le,eq⟩ := packedBit (p:=p) (AlgebraicIetf.toWords (z.1.keys v).B) i j k
  have bound : keyPos p i j k < 8*p.pkBytes := by unfold keyPos Profile.pkBytes; omega
  have h := congrFun (key_eq z v) ⟨_,bound⟩
  change (serial true z)[v.val*(8*p.pkBytes)+keyPos p i j k]? =
    (field ((z.1.keys v).seedA.append (Ietf.Pack p (AlgebraicIetf.toWords
      (z.1.keys v).B))))[0+keyPos p i j k]? at h
  erw [h,Nat.zero_add,append,keyPos,right (field_length _)]
  exact eq

def matrixPos (p : Profile) (i j : Fin p.n) (k : Fin p.d) :=
  (finProdFinEquiv (i,finProdFinEquiv (j,k))).val

theorem matrixBit (z : Packet p u c) (v : Fin u) (i j : Fin p.n) (k : Fin p.d) :
    (serial true z)[inputSize p u c + v.val*(p.n*(p.n*p.d)) + matrixPos p i j k]? =
      some ((BitVec.ofFin (z.2 v i j)).getLsbD k) := by
  have h := congrFun (matrix_eq z v) (finProdFinEquiv (i,finProdFinEquiv (j,k)))
  exact h.trans (congrArg some (MatrixOracle.encodeCache_at (fun _ : Fin 1 => z.2 v) 0 i j k))

def bodyOffset (p : Profile) (j : ℕ) :=
  8*p.saltBytes + (8*p.secBytes + (8*p.secBytes + j))

def fallbackPos (p : Profile) : Source.Position p → ℕ
  | .inl (i,j,k) => bodyOffset p (packedPos p i j k)
  | .inr (.inl (i,j,k)) =>
    bodyOffset p (8*p.packedBytes 8 p.n + packedPos p i j k)
  | .inr (.inr (i,b)) => 8*i.val+b.val

private theorem fallbackCode (x : Routed.Joint.Switch.Focus.Challenge p) (b : Source.Position p) :
    fallbackPos p b < challengeSize p ∧
      (Block.write (piece p) x)[fallbackPos p b]? =
        some (Source.fill (p:=p) (x.2.2.2.1,x.1) b) := by
  obtain ⟨s,a,d,t,e⟩ := x
  change fallbackPos p b < challengeSize p ∧
    (field s ++ (field a ++ (field d ++ ((fields p).body t ++ field e))))[fallbackPos p b]? =
      some (Source.fill (p:=p) (t,s) b)
  have body {j : ℕ} (h : j < 8*(p.packedBytes 8 p.n + p.packedBytes 8 8)) :
      bodyOffset p j < challengeSize p ∧
      (field s ++ (field a ++ (field d ++ ((fields p).body t ++ field e))))[bodyOffset p j]? =
        (field (Ietf.Pack p (AlgebraicIetf.toWords t.B')) ++
         field (Ietf.Pack p (AlgebraicIetf.toWords t.C)))[j]? := by
    refine ⟨by unfold bodyOffset challengeSize;omega,?_⟩
    rw [bodyOffset,right (field_length s),right (field_length a),right (field_length d),
      List.getElem?_append_left (by exact h.trans_eq (field_length _).symm)]
    exact congrArg (fun xs : List Bool => xs[j]?)
      (append (Ietf.Pack p (AlgebraicIetf.toWords t.B')) (Ietf.Pack p (AlgebraicIetf.toWords t.C)))
  rcases b with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,b⟩
  · obtain ⟨h,f⟩ := packedBit (p:=p) (AlgebraicIetf.toWords t.B') i j k
    obtain ⟨l,r⟩ := body (j:=packedPos p i j k) (by omega)
    rw [List.getElem?_append_left (l₁:=field (Ietf.Pack p (AlgebraicIetf.toWords t.B'))) (by rw [field_length];exact h)] at r
    exact ⟨l,r.trans f⟩
  · obtain ⟨h,f⟩ := packedBit (p:=p) (AlgebraicIetf.toWords t.C) i j k
    obtain ⟨l,r⟩ := body (j:=8*p.packedBytes 8 p.n+packedPos p i j k) (by omega)
    rw [right (field_length _)] at r
    exact ⟨l,r.trans f⟩
  · refine ⟨by simp only [fallbackPos,challengeSize]; omega,?_⟩
    rw [fallbackPos,List.getElem?_append_left (by rw [field_length];omega)]
    exact fieldBit s _ _ i.isLt b.isLt

theorem fallbackBit [NeZero u] [NeZero c] (z : Packet p u c) (b : Source.Position p) :
    (serial true z)[u*(8*p.pkBytes) + u*(8*p.secBytes) + fallbackPos p b]? =
      some (Source.fill (p:=p) (z.1.body (0,0),z.1.salt (0,0)) b) := by
  obtain ⟨bound,eq⟩ := fallbackCode (p:=p) (Routed.Joint.Switch.Focus.challenge z 0 0) b
  have h := congrFun (challenge_eq z 0 0) ⟨_,bound⟩
  simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero] at h
  change (serial true z)[u*(8*p.pkBytes)+u*(8*p.secBytes)+fallbackPos p b]? =
    (Block.write (piece p) (Routed.Joint.Switch.Focus.challenge z 0 0))[0+fallbackPos p b]? at h
  rw [h,Nat.zero_add,eq]
  rfl

end
end Free.Compact.Machine.Mark.Route.PacketBit
end Frodo.Security.SeedOnly.UniformGate
