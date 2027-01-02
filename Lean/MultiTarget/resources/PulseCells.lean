import DispatchAdaptive
import DirectEventHardware
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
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
open Control.Structural (Pass Inst tick)
open NormalForm.BitCircuit Hardware QuantumSparseStorage.Reversible
variable {b k d : ℕ}

/-! Each live clock carries a pass, a remaining tick and the next record
index. A hit freezes one answer bit. All other replay wires can continue
advancing even after the answer has been latched. -/
abbrev Phase (b : ℕ) := Bool × Option (Fin (b+1))
abbrev Time (b : ℕ) := Phase b × Fin (b+1) × Fin (b+1)
abbrev Pin (p : Profile) (w u c b k : ℕ) := Cell p w u c k ⊕ Option (Time b)

def phase : Phase b → Pass
  | (false,none) => .off
  | (true,none) => .boot
  | (false,some i) => .pre i.val
  | (true,some i) => .post i.val

def stopAt (b i : ℕ) : Fin (b+1) := ⟨min i b, by omega⟩

def encode (b : ℕ) : Pass → Phase b
  | .off => (false,none)
  | .boot => (true,none)
  | .pre i => (false,some (stopAt b i))
  | .post i => (true,some (stopAt b i))

def clock (b : ℕ) (A : Pass) (i r : ℕ) : Time b :=
  (encode b A,stopAt b i,stopAt b r)

def extend {I J : Type} : Expr I → Expr (I ⊕ J)
  | .var i => .var (.inl i)
  | .bit v => .bit v
  | .lut f a b c => .lut f (extend a) (extend b) (extend c)

theorem extend_ok {I J : Type} (e : Expr I) (x : I → Bool) (y : J → Bool) :
    (extend e).eval (Sum.elim x y) = e.eval x := by
  induction e <;> simp [extend,Expr.eval, *]

theorem extend_size {I J : Type} (e : Expr I) : (extend (J:=J) e).size = e.size := by
  induction e <;> simp [extend,Expr.size, *]

variable (f : Output p w u → Bool)
def hit (d : ℕ) (v : Option (Code p w u)) := f (emit d v) ^^ f none
def next (op : Opcode p) (z : Key p w u c) (t : Time b) : Option (Time b) → Bool :=
  match pulse (phase t.1) t.2.1.val op z with
  | .inl v => fun j => j.isNone && hit f t.2.2.val v
  | .inr (A,i,k) => fun j => decide (j = some (clock b A i (t.2.2.val+k)))

variable [NeZero u]
def selector (op : Opcode p) (j : Option (Time b)) (x : Key p w u c × Time b) :
    Expr (Pin p w u c b (k+1)) :=
  both (extend (guard op x.1)) (both (.var (.inr (some x.2))) (.bit (next f op x.1 x.2 j)))

def layer (op : Opcode p) : Pin p w u c b k → Expr (Pin p w u c b (k+1))
  | .inl i => extend (sendBit op i)
  | .inr j => either (both (.var (.inr none)) (.bit j.isNone))
      (anyOf (selector f op j))

def latched (bit : Bool) (j : Option (Time b)) := j.isNone && bit
def active (t : Time b) (j : Option (Time b)) := decide (j = some t)
def word (bits : PortBit p w u c → Bool) (s : Status p w u c) (y : Option (Time b) → Bool) :
    Pin p w u c b k → Bool := Sum.elim (value bits s) y
variable (V : View p u c) (bits : PortBit p w u c → Bool) (ok : Staged V bits)
include ok

theorem propagate (op : Opcode p) (s : Status p w u c) (v : Bool) :
    eval (layer (b:=b) (k:=k) f op) (word bits s (latched v)) =
      word bits (advance V op s) (latched v) := by
  funext i
  cases i with
  | inl i =>
    simp only [eval,layer,word,Sum.elim_inl,extend_ok,sendBit_eval V bits ok]
  | inr j =>
    apply Bool.eq_iff_iff.mpr
    simp [eval,layer,word,either,both,Expr.eval,any_eval,selector,latched,Bool.and_comm]

theorem arrive (op : Opcode p) (r : Cursors p w u) (s : Head p u c) (t : Time b) :
    eval (layer (k:=k) f op) (word bits (.inl (r,s)) (active t)) =
      word bits (advance V op (.inl (r,s))) (next f op (key V op r s) t) := by
  funext i
  cases i with
  | inl i => simp only [eval,layer,word,Sum.elim_inl,extend_ok,sendBit_eval V bits ok]
  | inr j =>
    apply Bool.eq_iff_iff.mpr
    simp [eval,layer,word,either,both,Expr.eval,any_eval,selector,active,extend_ok,
      guard_eval bits r s V ok]

theorem dead (op : Opcode p) (s : Cut p w) (t : Time b) :
    eval (layer (k:=k) f op) (word bits (.inr s) (active t)) =
      word bits (advance V op (.inr s)) (latched false) := by
  funext i
  cases i with
  | inl i => simp only [eval,layer,word,Sum.elim_inl,extend_ok,sendBit_eval V bits ok]
  | inr j =>
    apply Bool.eq_iff_iff.mpr
    simp [eval,layer,word,either,both,Expr.eval,any_eval,selector,active,extend_ok,
      guard_off,latched]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
