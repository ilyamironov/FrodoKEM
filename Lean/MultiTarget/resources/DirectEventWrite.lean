import DirectEventGuard

/-! Once a row is fixed, every new state bit is either a constant,
an old wire, or an OR with a constant. Probe counters shift by one,
and the record stream shifts by zero, one or two positions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open NormalForm.BitCircuit
variable {k d : ℕ}

def bump (i : Fin (2*k+2)) (d : Fin 3) : Fin (2*(k+1)+2) :=
  ⟨d.val + i.val,by omega⟩

def nextCount (c i : ℕ) : Option (Fin c) :=
  if e : i+1 < c then some ⟨_,e⟩ else none

def write (r : Cursors p w u) (shift : Fin 3) (probe : Bool)
    (fresh : Option (Slot u c × Cipher p)) : Cell p w u c k → Formula p w u c (k+1)
  | .port j => .var (.port j)
  | .halted _ => .bit false
  | .cursor i => .bit (decide (r = i))
  | .tag i t => .var (.tag (bump i shift) t)
  | .before i => .var (.before (if probe then i.succ else i.castSucc))
  | .last => .var .last
  | .number i j =>
    match fresh with
    | some (l,_) =>
      if i = l.1 then .bit (decide (nextCount c l.2.val = j)) else .var (.number i j)
    | none => .var (.number i j)
  | .refusal i ct =>
    match fresh with
    | some (l,a) =>
      either (.bit (decide ((l.1,a.1,a.2) = (i,ct.1,ct.2)))) (.var (.refusal i ct))
    | none => .var (.refusal i ct)

def stop (x : Cut p w) : Cell p w u c k → Formula p w u c (k+1)
  | .port j => .var (.port j)
  | i => .bit (finalBit x i)

variable [NeZero u]

def cell (op : Opcode p) (r : Cursors p w u) (i : Cell p w u c k) :
    Move p w u c → Formula p w u c (k+1)
  | .halt x => stop x i
  | .stay y => write (updateState op r y) 0 false none i
  | .lane => write (updateState op r (idle p)) 0 true none i
  | .observe v => write (updateState op r (v,(idle p).2)) 1 false none i
  | .record j ct ret => write (updateState op r (false,challengeBits (ct,ret))) 0 false
      (some (j,ct)) i
  | .decap v => write (updateState op r (false,decapBits (some v))) 2 true none i

theorem write_size (r : Cursors p w u) (shift : Fin 3) (probe : Bool)
    (fresh : Option (Slot u c × Cipher p)) (i : Cell p w u c k) :
    (write r shift probe fresh i).size ≤ 1 := by
  cases i <;> cases fresh <;> simp [write,either,Expr.size]
  split <;> simp [Expr.size]

theorem cell_size (op : Opcode p) (r : Cursors p w u) (i : Cell p w u c k)
    (g : Move p w u c) : (cell op r i g).size ≤ 1 := by
  cases g with
  | halt => cases i <;> exact Nat.zero_le _
  | _ => rw [cell]; exact write_size _ _ _ _ _

variable (bits : PortBit p w u c → Bool) (r : Cursors p w u) (s : Head p u c)

theorem cell_eval (op : Opcode p) (i : Cell p w u c k) (g : Move p w u c) :
    (cell op r i g).eval (value bits (.inl (r,s))) = value bits (commit op r s g) i := by
  have shift1 (j : ℕ) : s.log.tail[j]? = s.log[1+j]? := by
    rw [Nat.add_comm]
    cases s.log <;> simp
  have shift2 (j : ℕ) : s.log.tail.tail[j]? = s.log[2+j]? := by
    rw [Nat.add_comm]
    cases s.log with
    | nil => simp
    | cons a l => cases l <;> simp
  cases g with
  | halt => cases i <;> rfl
  | stay => cases i <;> simp [cell,write,Expr.eval,value,liveBit,commit,bump]
  | lane => cases i <;>
    simp [cell,write,Expr.eval,value,liveBit,commit,counter,bump,after,advance_threshold]; rfl
  | observe => cases i <;>
    simp [cell,write,Expr.eval,value,liveBit,commit,counter,bump,shift1]; rfl
  | decap => cases i <;>
    simp [cell,write,Expr.eval,value,liveBit,commit,counter,bump,after,shift2,advance_threshold]; rfl
  | record j ct ret =>
    cases i <;> simp [cell,write,Expr.eval,value,liveBit,commit,bump,either]
    case number a b =>
      by_cases e : a = j.1 <;> simp [e,counter,nextCount,Expr.eval,value,liveBit] <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
