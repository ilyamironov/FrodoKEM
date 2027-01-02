import DirectEventRun
import SparseCircuit
import ReaderRank

/-! One-hot encoding for the mutable banks. A layer needs only two
more records and one more probe-threshold bit than its successor. -/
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

abbrev PortBit (p : Profile) (w u c : ℕ) :=
  (Address p u c × Data p) ⊕
  (Slot u c × (Derive p ⊕ Final p)) ⊕
  Flag p ⊕ Fin (w+1) ⊕ Unit

def env (V : View p u c) (m : Slot u c → Field p) (b : Field p)
    (free : Field p) (addr : Figure5QuantumCPA.Addr p) (work : Bits (w+1)) :
    PortBit p w u c → Bool
  | .inl (a,z) => decide (load V a = z)
  | .inr (.inl (j,.inl a)) => decide (a = (V.pk j.1,m j,V.salt j))
  | .inr (.inl (j,.inr a)) => decide (a = (V.body j,V.salt j,V.pad j (m j)))
  | .inr (.inr (.inl z)) => decide (pair (laneLabels addr) = z)
  | .inr (.inr (.inr (.inl i))) => work i
  | .inr (.inr (.inr (.inr _))) => decide (free = b)

inductive Cell (p : Profile) (w u c k : ℕ)
  | port (j : PortBit p w u c)
  | halted (x : Cut p w)
  | cursor (r : Cursors p w u)
  | tag (i : Fin (2*k+2)) (v : Option (Tag p))
  | before (i : Fin (k+1))
  | last
  | number (i : Fin u) (j : Option (Fin c))
  | refusal (i : Fin u) (ct : Cipher p)
  deriving Fintype

/-! These operands depend only on the fixed profile. The tables are
never used to order a growing sum, product, wire or record index. -/
instance (priority := low) bytesRank (n : ℕ) : Rank (Ietf.Bytes n) :=
  ⟨(Fintype.equivFin _).symm⟩

instance (priority := low) bodyRank (p : Profile) : Rank (Body p) :=
  ⟨(Fintype.equivFin _).symm⟩

instance (priority := low) pubRank (p : Profile) : Rank (Pub p) :=
  ⟨(Fintype.equivFin _).symm⟩

instance (priority := high) tagRank (p : Profile) : Rank (Tag p) :=
  Rank.transport (Tag.proxyTypeEquiv p)

instance (priority := high) cutRank (p : Profile) (w : ℕ) : Rank (Cut p w) :=
  Rank.transport (cutCode p w).symm

instance (priority := high) cursorsRank (p : Profile) (w u : ℕ) : Rank (Cursors p w u) :=
  Rank.transport (stateEquiv p w u).symm

instance (priority := high) cellRank (p : Profile) (w u c k : ℕ) : Rank (Cell p w u c k) :=
  Rank.transport (Cell.proxyTypeEquiv p w u c k)

def threshold (i : Option ℕ) (j : ℕ) : Bool :=
  i.elim false fun v => decide (v ≤ j)

theorem advance_threshold (i : Option ℕ) (j : ℕ) :
    threshold (i.map Nat.pred) j = threshold i (j+1) := by
  rcases i with _|(_|n) <;> simp [threshold]

theorem first_threshold (i : Option ℕ) : threshold i 0 = decide (i = some 0) := by
  cases i <;> simp [threshold]

def liveBit (r : Cursors p w u) (s : Head p u c) : Cell p w u c k → Bool
  | .cursor j => decide (r = j)
  | .tag i t => decide (s.log[i.val]? = t)
  | .before i => threshold s.index i.val
  | .last => decide (s.index = none)
  | .number i j => decide (counter s i = j)
  | .refusal i ct => s.blocked i ct
  | _ => false

def finalBit (x : Cut p w) : Cell p w u c k → Bool
  | .halted y => decide (x = y)
  | _ => false

def value (bits : PortBit p w u c → Bool) (z : Status p w u c) : Cell p w u c k → Bool
  | .port j => bits j
  | i => match z with
    | .inr y => finalBit y i
    | .inl (r,s) => liveBit r s i

abbrev Formula (p : Profile) (w u c k : ℕ) := Expr (Cell p w u c k)
abbrev Bus (p : Profile) (w u c k : ℕ) := Cell p w u c k → Bool

variable {I A : Type}

def both (a b : Expr I) := Expr.lut (fun x y _ => x && y) a b (.bit false)
def either (a b : Expr I) := Expr.lut (fun x y _ => x || y) a b (.bit false)
def eqBit (a : Expr I) (b : Bool) := Expr.lut (fun x _ _ => decide (x = b)) a (.bit false) (.bit false)
def disj (f : A → Expr I) : List A → Expr I
  | [] => .bit false
  | x::xs => either (f x) (disj f xs)

theorem disj_eval (f : A → Expr I) (xs : List A) (b : I → Bool) :
    (disj f xs).eval b = true ↔ ∃ i ∈ xs, (f i).eval b = true := by
  induction xs with
  | nil => simp [disj,Expr.eval]
  | cons i xs ih =>
    simp [disj,Expr.eval,either,ih]

def anyOf [Fintype A] [Rank A] (f : A → Expr I) :=
  disj f (Rank.ordered A)

theorem any_eval [Fintype A] [Rank A] (f : A → Expr I) (b : I → Bool) :
    (anyOf f).eval b = true ↔ ∃ i, (f i).eval b = true := by
  simp [anyOf,disj_eval]

theorem disj_size (f : A → Expr I) (xs : List A) (h : ∀ i, (f i).size ≤ d) :
    (disj f xs).size ≤ xs.length*(d+1) := by
  induction xs with
  | nil => simp [disj,Expr.size]
  | cons i xs ih =>
    have := h i
    simp only [disj,either,Expr.size,List.length_cons,Nat.succ_mul]
    omega

theorem any_size [Fintype A] [Rank A] (f : A → Expr I) (h : ∀ i, (f i).size ≤ d) :
    (anyOf f).size ≤ Fintype.card A*(d+1) := by
  simpa [anyOf] using disj_size f (Rank.ordered A) h

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
