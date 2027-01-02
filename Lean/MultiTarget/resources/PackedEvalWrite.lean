import PackedEvalPins

/-! The cursor multiplexers and register transfers for a single row. -/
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


def drive (y : Option (Reply p)) : Compact.Pin p w u → Gate p w u c (k+1)
  | .live b => .var (.reg b)
  | .answer i => match y with
    | some a => .bit (a.2 i)
    | none => .var (.tag 1 (.inr (.inr i)))
  | .measured => .bit (y.elim false Prod.fst)
  | .zero => .bit false

def socket (y : Option (Reply p)) (a : Socket p w u) : Gate p w u c (k+1) :=
  .lut (fun v _ _ => v ^^ a.2) (drive y a.1) (.bit false) (.bit false)

def feeds (s : Store p u c) (y : Option (Reply p)) (v : Reply p) : Prop :=
  match y with
  | some a => v = a
  | none => ∃ x, s.log.tail.head? = some (.reply x) ∧ v = (false,decapBits (some x))

variable (d : Public p u c) (r : Cursors p w u) (s : Store p u c)

theorem head1 {A : Type} (xs : List A) : xs[1]? = xs.tail.head? := by
  cases xs with
  | nil => rfl
  | cons _ xs => cases xs <;> rfl

theorem head2 {A : Type} (xs : List A) (i : ℕ) : xs[2+i]? = xs.tail.tail[i]? := by
  rw [Nat.add_comm]
  cases xs with
  | nil => simp
  | cons _ xs => cases xs <;> simp

theorem socket_ok (y : Option (Reply p)) (v : Reply p) (hy : feeds s y v)
    (a : Socket p w u) : (socket y a (k:=k)).eval (live d r s) = inputs (bits r) v a := by
  rcases a with ⟨b,z⟩
  cases y with
  | some a => change v = a at hy; subst v; cases b <;> rfl
  | none =>
    obtain ⟨x,h,rfl⟩ := hy
    cases b with
    | answer i =>
      change (tagBit s.log[1]? (.inr (.inr i)) ^^ z) = _
      rw [head1,h]
      rfl
    | _ => rfl

theorem socket_size (y : Option (Reply p)) (a : Socket p w u) :
    (socket y a (k:=k) (c:=c)).size = 1 := by
  rcases a with ⟨b,z⟩
  cases b <;> cases y <;> rfl

variable [NeZero u]

def cursor (op : Opcode p) (y : Option (Reply p)) (b : Bit p w u) :
    Gate p w u c (k+1) :=
  Mux (.var (.reg .skip)) (socket y (Compact.hold b)) (socket y (Compact.source op b))

theorem cursor_ok (op : Opcode p) (y : Option (Reply p)) (v : Reply p) (hy : feeds s y v)
    (b : Bit p w u) :
    (cursor op y b (k:=k)).eval (live d r s) = bits (updateState op r v) b := by
  rw [cursor,mux_eval,socket_ok d r s y v hy,socket_ok d r s y v hy,← mux_ok]
  unfold Compact.mux
  change (if bits r .skip then _ else _) = _
  split <;> rfl

def transfer (op : Opcode p) (y : Option (Reply p)) (shift : Fin 3) (probe : Bool)
    (fresh : Option (Slot u c)) : Row p w u c k
  | .on => .bit true
  | .reg b => cursor op y b
  | .tag i j => .var (.tag (bump i shift) j)
  | .before i => .var (.before (if probe then i.succ else i.castSucc))
  | .last => .var .last
  | .number i =>
    match fresh with
    | some j => if i.1 = j.1 then .bit (decide (j.2.val + 1 = i.2.val)) else .var (.number i)
    | none => .var (.number i)
  | .issued i =>
    match fresh with
    | some j => either (.bit (decide ((j.1,(d j).1) = (i.1,(d i).1)))) (.var (.issued i))
    | none => .var (.issued i)
  | .answer _ => .bit false

theorem transfer_size (op : Opcode p) (y : Option (Reply p)) (shift : Fin 3) (probe : Bool)
    (fresh : Option (Slot u c)) (i : WireBit p w u c k) :
    (transfer d op y shift probe fresh i).size ≤ 3 := by
  cases i with
  | reg => simp [transfer,cursor,Mux,Expr.size,socket_size]
  | number j => cases fresh <;> simp only [transfer] <;> try split
                all_goals simp [Expr.size]
  | _ => cases fresh <;> exact (by simp [transfer,either,Expr.size])

def stay (op : Opcode p) (v : Reply p) : Row p w u c k :=
  transfer d op (some v) 0 false none

theorem stay_ok (op : Opcode p) (v : Reply p) (i : WireBit p w u c k) :
    (stay d op v i).eval (live d r s) = live d (updateState op r v) s i := by
  cases i with
  | reg => exact cursor_ok d r s op (some v) v rfl _
  | _ => simp [stay,transfer,Expr.eval,live,bump]

theorem observe_ok (op : Opcode p) (b : Bool) (i : WireBit p w u c k) :
    let v : Reply p := (b,(idle p).2)
    (transfer d op (some v) 1 false none i).eval (live d r s) =
      live d (updateState op r v) {s with log := s.log.tail} i := by
  have shift (j : ℕ) : s.log[1+j]? = s.log.tail[j]? := by
    rw [Nat.add_comm]
    cases s.log <;> simp
  cases i with
  | reg => exact cursor_ok d r s op (some _) _ rfl _
  | _ => simp [transfer,Expr.eval,live,bump,shift,flag]

theorem lane_ok (op : Opcode p) (i : WireBit p w u c k) :
    (transfer d op (some (idle p)) 0 true none i).eval (live d r s) =
      live d (updateState op r (idle p)) (s.bump s.log) i := by
  cases i with
  | reg => exact cursor_ok d r s op (some _) _ rfl _
  | number => rfl
  | _ => simp [transfer,Expr.eval,live,bump,flag,Store.bump,advance_threshold]

theorem reply_ok (op : Opcode p) (x : Field p) (h : s.log.tail.head? = some (.reply x))
    (i : WireBit p w u c k) :
    (transfer d op none 2 true none i).eval (live d r s) =
      live d (updateState op r (false,decapBits (some x))) (s.bump s.log.tail.tail) i := by
  cases i with
  | reg => exact cursor_ok d r s op none _ ⟨x,h,rfl⟩ _
  | number => rfl
  | _ => simp [transfer,Expr.eval,live,bump,flag,Store.bump,advance_threshold,head2]

def issueRow (op : Opcode p) (j : Slot u c) : Row p w u c k :=
  transfer d op (some (false,challengeBits (d j))) 0 false (some j)

theorem issue_ok (op : Opcode p) (j : Slot u c) (i : WireBit p w u c k) :
    (issueRow d op j i).eval (live d r s) =
      live d (updateState op r (false,challengeBits (d j))) (s.add j (d j).1) i := by
  cases i with
  | reg => exact cursor_ok d r s op (some _) _ rfl _
  | number a => by_cases e : a.1 = j.1 <;>
      simp [issueRow,transfer,Expr.eval,live,Store.add,e]
  | issued a =>
    simp only [issueRow,transfer,either,Expr.eval,live,flag,Store.add,hits_cons]
  | last => rfl
  | _ => simp [issueRow,transfer,Expr.eval,live,bump,Store.add]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
