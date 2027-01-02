import PackedEvalWrite

/-! One bounded Boolean layer per opcode. All alternatives of a challenge are
indexed by public slots. The only dynamic submission key comes from the latch. -/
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


def request (a : Option (Cipher p)) : Row p w u c k
  | .answer (.inl j) => .bit (decide (j = 1))
  | .answer (.inr (.inr (.inl i))) => .var (.reg (.user i))
  | .answer (.inr (.inr (.inr (.inl j)))) => payload a j
  | .answer (.inr (.inr (.inr (.inr j)))) => .var (.tag 0 (.inr (.inl j)))
  | _ => .bit false

def again : Row p w u c k
  | .answer j => .var (.answer j)
  | _ => .bit false

def transform : Row p w u c k := fun b => .bit (frozen .transform b)

def tag (j : Fin 4) : Gate p w u c (k+1) := .var (.tag 0 (.inl j))

theorem request_size (a : Option (Cipher p)) (i : WireBit p w u c k) :
    (request a i).size = 0 := by
  cases i with
  | answer j => rcases j with _|_|_|_|_ <;> cases a <;> rfl
  | _ => rfl

variable (d : Public p u c) (r : Cursors p w u) (s : Store p u c)

theorem request_ok (a : Option (Cipher p)) (x : Option (Derive p))
    (e : s.log.head? = some (.selection x)) (i : WireBit p w u c k) :
    (request a i).eval (live d r s) =
      frozen (.request r.user (a.getD (ciphertext r.latch)) x) i := by
  cases i with
  | answer j =>
    rcases j with _|_|_|j|j
    · rfl
    · rfl
    · rfl
    · exact payload_ok d r s a j
    · change tagBit s.log[0]? (.inr (.inl j)) = _
      have h : s.log[0]? = s.log.head? := by cases s.log <;> rfl
      rw [h,e]
      rfl
  | _ => rfl

variable [NeZero u]

def challenge (op : Opcode p) : Row p w u c k := fun i =>
  disj (fun j => .lut (fun x y z => x && (y && z)) (.var (.reg (.user j.1)))
    (.var (.number j)) (issueRow d op j i)) (slots u c)

def observe (op : Opcode p) : Row p w u c k := fun i =>
  Mux (tag 0) (transfer d op (some (false,(idle p).2)) 1 false none i)
    (Mux (tag 1) (transfer d op (some (true,(idle p).2)) 1 false none i) (.bit false))

def lane (op : Opcode p) : Row p w u c k := fun i =>
  Mux (.var (.before 0)) (transform i) (transfer d op (some (idle p)) 0 true none i)

def submit (op : Opcode p) (a : Option (Cipher p)) : Row p w u c k := fun i =>
  Mux (deniedGate d a) (stay d op (false,decapBits none) i)
    (Mux (tag 2) (Mux (.var (.before 0)) (request a i)
      (Mux (.var (.tag 1 (.inl 3))) (transfer d op none 2 true none i) (.bit false)))
      (.bit false))

theorem zero_reject (i : WireBit p w u c k) : frozen .reject i = false := by
  cases i <;> rfl

theorem challenge_ok (op : Opcode p) (i : WireBit p w u c k) :
    (challenge d op i).eval (live d r s) =
      encode d k (perform d op r s (.challenge r.user)) i := by
  apply Bool.eq_iff_iff.mpr
  rw [challenge,disj_eval]
  simp only [all_slots,true_and,Expr.eval,live,bits,decide_eq_true_eq,
    Bool.and_eq_true,issue_ok,perform]
  by_cases e : (s.count r.user).val < c
  · rw [dite_eq_left e]
    let j : Slot u c := (r.user,⟨(s.count r.user).val,e⟩)
    constructor
    · rintro ⟨⟨a,l⟩,he,h,h'⟩
      change a = r.user at he
      subst a
      have eq : l = j.2 := Fin.ext h.symm
      subst l
      exact h'
    · exact fun h => ⟨j,rfl,rfl,h⟩
  · rw [dite_eq_right e]
    simp only [encode,zero_reject,Bool.false_eq_true,iff_false]
    rintro ⟨⟨a,l⟩,he,h,_⟩
    change a = r.user at he
    subst a
    exact e (h.symm ▸ l.isLt)

theorem observe_row_ok (op : Opcode p) (i : WireBit p w u c k) :
    (observe d op i).eval (live d r s) =
      encode d k (perform d op r s (.observe r.target)) i := by
  have h : s.log[0]? = s.log.head? := by cases s.log <;> rfl
  rcases e : s.log.head? with _|(_|_)|_|_
  all_goals simp [observe,mux_eval,tag,Expr.eval,live,h,e,tagBit,perform,
    encode,zero_reject,observe_ok]

theorem lane_row_ok (op : Opcode p) (i : WireBit p w u c k) :
    (lane d op i).eval (live d r s) =
      encode d k (perform d op r s .transform) i := by
  by_cases e : s.index = some 0 <;>
    simp [lane,mux_eval,transform,Expr.eval,live,first_threshold,e,perform,encode,lane_ok]

theorem submit_ok (hs : supplied d s) (op : Opcode p) (a : Option (Cipher p))
    (i : WireBit p w u c k) :
    (submit d op a i).eval (live d r s) =
      encode d k (perform d op r s (.submit r.user (a.getD (ciphertext r.latch)))) i := by
  have h : s.log[0]? = s.log.head? := by cases s.log <;> rfl
  rw [submit,mux_eval,denied_ok d r s hs,perform]
  split
  · exact stay_ok d r s _ _ i
  rcases e : s.log.head? with _|(_|_)|x|_
  all_goals simp [mux_eval,tag,Expr.eval,live,h,e,tagBit,first_threshold,encode,zero_reject]
  by_cases z : s.index = some 0
  · simpa [z,encode] using request_ok d r s a x e i
  · rcases t : s.log.tail.head? with _|(_|_)|_|y
    all_goals simp [z,head1,t,zero_reject]
    exact reply_ok d r s op y t i

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
