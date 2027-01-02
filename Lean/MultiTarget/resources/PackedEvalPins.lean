import PackedEval
import UniformSourceCost

/-! Binary register of the history controller. The only denial bits are
indexed by the public slots. The countdown and the next two records are
accessible by shifts. No register is indexed by a command or a key. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k : ℕ}

theorem word_bit {n : ℕ} (b : Bits n) (i : Fin n) : (word b).getLsbD i = b i := by
  rw [word,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD]

theorem unpack (b : Position p → Bool) : fill (ciphertext b) = b := by
  funext i
  rcases i with ⟨a,j,k⟩ | ⟨a,j,k⟩ | ⟨a,j⟩
  · simpa [fill,ciphertext] using word_bit (fun m => b (.inl (a,j,m))) k
  · simpa [fill,ciphertext] using word_bit (fun m => b (.inr (.inl (a,j,m)))) k
  · simpa! [fill,ciphertext,Vector.get] using word_bit (fun m => b (.inr (.inr (a,m)))) j

def supplied (d : Public p u c) (s : Store p u c) : Prop :=
  ∀ a ∈ s.issued, ∃ j : Slot u c, a = (j.1,(d j).1)

theorem supplied_add (d : Public p u c) (s : Store p u c) (hs : supplied d s) (j : Slot u c) :
    supplied d (s.add j (d j).1) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | e
  · exact ⟨j,rfl⟩
  · exact hs a e

theorem hits_iff (xs : List (Entry p u)) (i : Fin u) (ct : Cipher p) :
    hits xs i ct = true ↔ (i,ct) ∈ xs := by
  simp [hits,compareBits_ok,entry_inj.eq_iff]

def flag (d : Public p u c) (s : Store p u c) (j : Slot u c) :=
  hits s.issued j.1 (d j).1

theorem hits_slots (d : Public p u c) (s : Store p u c) (hs : supplied d s)
    (i : Fin u) (ct : Cipher p) :
    hits s.issued i ct = true ↔
      ∃ j : Slot u c, j.1 = i ∧ (d j).1 = ct ∧ flag d s j = true := by
  simp only [flag,hits_iff]
  constructor
  · intro e
    obtain ⟨j,h⟩ := hs _ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨j,rfl,rfl,e⟩
  · rintro ⟨j,rfl,rfl,h⟩
    exact h

abbrev AddrPin (p : Profile) := Fin (1 + addressWidth p)
abbrev TagPin (p : Profile) := Fin 4 ⊕ AddrPin p ⊕ Fin (replyWidth p)

def tagBit (x : Option (Tag p)) : TagPin p → Bool
  | .inl i => match x with
    | some (.bit b) => if b then decide (i = 1) else decide (i = 0)
    | some (.selection _) => decide (i = 2)
    | some (.reply _) => decide (i = 3)
    | none => false
  | .inr (.inl j) => match x with
    | some (.selection a) => Physical.optional (Physical.address p) a j
    | _ => false
  | .inr (.inr j) => match x with
    | some (.reply v) => decapBits (some v) j
    | _ => false

abbrev EndPin (p : Profile) (w u : ℕ) :=
  Fin 2 ⊕ Fin (w+1) ⊕ Fin u ⊕ Position p ⊕ AddrPin p

def endBit : Decision p w u → EndPin p w u → Bool
  | .reject, _ => false
  | .result j, .inr (.inl i) => decide (i = j)
  | .transform, .inl j => decide (j = 0)
  | .request .., .inl j => decide (j = 1)
  | .request i _ _, .inr (.inr (.inl a)) => decide (a = i)
  | .request _ ct _, .inr (.inr (.inr (.inl j))) => fill ct j
  | .request _ _ x, .inr (.inr (.inr (.inr j))) => Physical.optional (Physical.address p) x j
  | _, _ => false

inductive WireBit (p : Profile) (w u c k : ℕ)
  | on
  | reg (b : Bit p w u)
  | tag (i : Fin (2*k+2)) (b : TagPin p)
  | before (i : Fin (k+1))
  | last
  | number (j : Slot u c)
  | issued (j : Slot u c)
  | answer (a : EndPin p w u)
  deriving Fintype

def live (d : Public p u c) (r : Cursors p w u) (s : Store p u c) :
    WireBit p w u c k → Bool
  | .on => true
  | .reg b => bits r b
  | .tag i j => tagBit s.log[i.val]? j
  | .before i => threshold s.index i.val
  | .last => decide (s.index = none)
  | .number j => decide ((s.count j.1).val = j.2.val)
  | .issued j => flag d s j
  | .answer _ => false

def frozen (y : Decision p w u) : WireBit p w u c k → Bool
  | .answer a => endBit y a
  | _ => false

def encode (d : Public p u c) (k : ℕ) : State p w u c → WireBit p w u c k → Bool
  | .inr y => frozen y
  | .inl (r,s) => live d r s

abbrev Gate (p : Profile) (w u c k : ℕ) := Expr (WireBit p w u c k)
abbrev Row (p : Profile) (w u c k : ℕ) := WireBit p w u c k → Gate p w u c (k+1)
def Mux {I : Type} (e a b : Expr I) := Expr.lut (fun x y z => if x then y else z) e a b

theorem mux_eval {I : Type} (e a b : Expr I) (x : I → Bool) :
    (Mux e a b).eval x = if e.eval x then a.eval x else b.eval x := rfl

def payload (a : Option (Cipher p)) (j : Position p) : Gate p w u c k :=
  match a with
  | some ct => .bit (fill ct j)
  | none => .var (.reg (.latch j))

theorem payload_ok (d : Public p u c) (r : Cursors p w u) (s : Store p u c)
    (a : Option (Cipher p)) (j : Position p) :
    (payload a j (k:=k)).eval (live d r s) = fill (a.getD (ciphertext r.latch)) j := by
  cases a
  · simp [payload,Expr.eval,live,bits,unpack]
  · rfl

def different (a : Option (Cipher p)) (t : Cipher p) : Gate p w u c k :=
  disj (fun i => eqBit (payload a ((position p).symm i)) (!fill t ((position p).symm i)))
    (List.finRange (latchWidth p))

theorem different_ok (d : Public p u c) (r : Cursors p w u) (s : Store p u c)
    (a : Option (Cipher p)) (t : Cipher p) :
    (different a t (k:=k)).eval (live d r s) = false ↔ t = a.getD (ciphertext r.latch) := by
  rw [← Bool.not_eq_true,different,disj_eval]
  simp only [List.mem_finRange,true_and,eqBit,Expr.eval,payload_ok,decide_eq_true_eq,
    not_exists]
  constructor
  · intro h
    apply Function.LeftInverse.injective (f:=fill) (g:=ciphertext) ciphertext_roundtrip
    funext j
    obtain ⟨i,rfl⟩ := (position p).symm.surjective j
    specialize h i
    revert h
    cases fill (a.getD (ciphertext r.latch)) ((position p).symm i) <;>
      cases fill t ((position p).symm i) <;> decide
  · rintro rfl i
    simp

def deniedGate (d : Public p u c) (a : Option (Cipher p)) : Gate p w u c k :=
  disj (fun j => Expr.lut (fun x y z => (x && !y) && z)
     (.var (.reg (.user j.1))) (different a (d j).1) (.var (.issued j))) (slots u c)

theorem denied_ok (d : Public p u c) (r : Cursors p w u) (s : Store p u c)
    (hs : supplied d s) (a : Option (Cipher p)) :
    (deniedGate d a (k:=k)).eval (live d r s) =
      hits s.issued r.user (a.getD (ciphertext r.latch)) := by
  apply Bool.eq_iff_iff.mpr
  rw [deniedGate,disj_eval,hits_slots d s hs]
  simp only [all_slots,true_and,Expr.eval,live,bits,Bool.and_eq_true,
    Bool.not_eq_true',different_ok,decide_eq_true_eq,and_assoc]

theorem denied_size (d : Public p u c) (a : Option (Cipher p)) :
    (deniedGate d a (w:=w) (k:=k)).size ≤ u*c*(latchWidth p*2+2) := by
  have aux (t : Cipher p) : (different a t (w:=w) (k:=k) (u:=u) (c:=c)).size ≤
      latchWidth p*2 := by
    unfold different
    simpa using disj_size (I:=WireBit p w u c k) (d:=1)
      (fun i => eqBit (payload a ((position p).symm i)) (!fill t ((position p).symm i)))
      (List.finRange (latchWidth p)) (by intro i; cases a <;> exact Nat.le_refl _)
  rw [← slot_count u c,deniedGate]
  apply disj_size (d:=latchWidth p*2+1)
  intro j
  have := aux (d j).1
  simp only [Expr.size]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
