import PackedBennettDevice
import PackedEval

/-! One fixed circuit per shape. Both the live labels and the challenge
labels are wire bundles, so the gate list is independent of their values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.PackedDetector
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Bennett PrivateCoins Assembly MatrixOracle
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}

section Lists
variable {I A : Type} {d : ℕ}

def anyOf (f : A → Bennett.Formula I) : List A → Bennett.Formula I
  | [] => .bit false
  | a::l => .join .or (f a) (anyOf f l)

theorem anyOf_eval (f : A → Bennett.Formula I) (x : I → Bool) (l : List A) :
    (anyOf f l).eval x = true ↔ ∃ a ∈ l, (f a).eval x = true := by
  induction l with
  | nil => simp [anyOf,Bennett.Formula.eval]
  | cons a l ih =>
    simp [anyOf,Bennett.Formula.eval,Bennett.Bin.eval,ih,or_and_right,exists_or]

theorem anyOf_nodes (f : A → Bennett.Formula I) (l : List A) (b : ℕ)
    (hf : ∀ a, (f a).nodes = b) : (anyOf f l).nodes = l.length*(b+1)+1 := by
  induction l with
  | nil => simp [anyOf,Bennett.Formula.nodes]
  | cons a l ih =>
    rw [anyOf,Bennett.Formula.nodes,hf,ih,List.length_cons,Nat.succ_mul]
    omega

def same (s t : Fin d → I) : List (Fin d) → Bennett.Formula I
  | [] => .bit true
  | i::l => .join .and (.join .eq (.var (s i)) (.var (t i))) (same s t l)

theorem same_eval (s t : Fin d → I) (x : I → Bool) (l : List (Fin d)) :
    (same s t l).eval x = true ↔ ∀ j ∈ l, x (s j) = x (t j) := by
  induction l with
  | nil => simp [same,Bennett.Formula.eval]
  | cons a l ih => simp [same,Bennett.Formula.eval,Bennett.Bin.eval,ih]

theorem same_nodes (s t : Fin d → I) (l : List (Fin d)) :
    (same s t l).nodes = 4*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [same,Bennett.Formula.nodes,ih,List.length_cons]; omega

theorem same_all (s t : Fin d → I) (x : I → Bool) :
    (same s t (List.finRange d)).eval x = true ↔ x ∘ s = x ∘ t := by
  simp [same_eval,funext_iff]

end Lists

abbrev A (p : Profile) := Figure5LimitedEncoding.bits p
abbrev F (p : Profile) := p.secBytes * 8

/-- On each side of the address comparison, the first bit indicates a
live request. The empty index denotes that request, followed by one row
per challenge. The other two bundles encode the field and work tests. -/
abbrev Input (p : Profile) (u c w : ℕ) :=
  (Bool × (Unit ⊕ Option (Slot u c) × Fin (A p))) ⊕
    (Bool × Fin (F p)) ⊕ (Bool × Fin (w+1))

def active (b : Bool) : Input p u c w := .inl (b,.inl ())
def lane (b : Bool) (j : Option (Slot u c)) (k : Fin (A p)) : Input p u c w :=
  .inl (b,.inr (j,k))
def fieldPin (b : Bool) (i : Fin (F p)) : Input p u c w := .inr (.inl (b,i))
def workPin (b : Bool) (i : Fin (w+1)) : Input p u c w := .inr (.inr (b,i))

def compareSide (b : Bool) (j : Slot u c) : Bennett.Formula (Input p u c w) :=
  .join .and (.var (active b))
    (same (lane b none) (lane b (some j)) (List.finRange (A p)))

def slot (j : Slot u c) : Bennett.Formula (Input p u c w) :=
  .join .or (compareSide false j) (compareSide true j)

def readBit (i : Fin (w+1)) : Bennett.Formula (Input p u c w) :=
  .join .and (.var (workPin false i)) (.var (workPin true i))

def circuit (p : Profile) (u c w : ℕ) : Bennett.Formula (Input p u c w) :=
  .join .or (anyOf slot (slots u c)) (.join .and
    (same (fieldPin false) (fieldPin true) (List.finRange (F p)))
    (anyOf readBit (List.finRange (w+1))))

def nodes (p : Profile) (u c w : ℕ) :=
  u*c*(8*A p+8) + 4*F p + 4*(w+1) + 5

theorem circuit_nodes (p : Profile) (u c w : ℕ) :
    (circuit p u c w).nodes = nodes p u c w := by
  have slotsize (j : Slot u c) :
      (slot j : Bennett.Formula (Input p u c w)).nodes = 8*A p+7 := by
    simp only [slot,compareSide,Bennett.Formula.nodes,same_nodes,List.length_finRange]
    omega
  simp only [circuit,nodes,Bennett.Formula.nodes,anyOf_nodes _ _ _ slotsize,slot_count,same_nodes,
    List.length_finRange,anyOf_nodes (readBit (p:=p) (u:=u) (c:=c)) _ 3 (fun _ => rfl)]
  ring

theorem inputs (p : Profile) (u c w : ℕ) :
    Fintype.card (Input p u c w) =
      2*(1+(u*c+1)*A p) + 2*F p + 2*(w+1) := by
  simp only [Input,Slot,GHS5.Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]
  ring

def live (z : Labels p) (b : Bool) : Option (Figure5QuantumCPA.Addr p) :=
  if b then z.final.map (fun a => .inr (.inr a))
  else z.derive.map (fun a => .inr (.inl a))

def pack (p : Profile) (a : Option (Figure5QuantumCPA.Addr p)) : Bits (A p) :=
  a.elim (fun _ => false) (privateAddr p)

theorem pack_ok (a : Option (Figure5QuantumCPA.Addr p)) (v : Figure5QuantumCPA.Addr p) :
    a.isSome = true ∧ pack p a = privateAddr p v ↔ a = some v := by
  cases a <;> simp [pack]

variable (V : View p u c) (m : Slot u c → Field p)

def row (j : Slot u c) (b : Bool) : Figure5QuantumCPA.Addr p :=
  if b then .inr (.inr (V.body j,V.salt j,V.pad j (m j)))
  else .inr (.inl (V.pk j.1,m j,V.salt j))

def wires (z : Labels p) (blank free : Field p) (req : Option (Fin (w+1)))
    (work : Bits (w+1)) : Input p u c w → Bool
  | .inl (b,.inl _) => (live z b).isSome
  | .inl (b,.inr (none,k)) => pack p (live z b) k
  | .inl (b,.inr (some j,k)) => privateAddr p (row V m j b) k
  | .inr (.inl (b,i)) => privateCode p (if b then free else blank) i
  | .inr (.inr (b,i)) => if b then work i else decide (req = some i)

variable (z : Labels p) (blank free : Field p) (req : Option (Fin (w+1))) (work : Bits (w+1))

theorem compare_ok (j : Slot u c) (b : Bool) :
    (compareSide b j).eval (wires V m z blank free req work) = true ↔
      live z b = some (row V m j b) := by
  rw [compareSide,Bennett.Formula.eval,Bennett.Bin.eval,Bool.and_eq_true,same_all]
  exact pack_ok _ _

theorem slot_ok (j : Slot u c) :
    (slot j).eval (wires V m z blank free req work) = matchAt V m z j := by
  apply Bool.eq_iff_iff.mpr
  rw [slot,Bennett.Formula.eval,Bennett.Bin.eval,Bool.or_eq_true,compare_ok,compare_ok]
  cases e : z.derive <;> cases e' : z.final <;> simp [matchAt,live,row,e,e']

theorem mark_ok :
    (anyOf slot (slots u c)).eval (wires V m z blank free req work) = mark V m z := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyOf_eval,slot_ok,mark,List.any_eq_true]

theorem circuit_ok :
    (circuit p u c w).eval (wires V m z blank free req work) =
      (mark V m z || (decide (free = blank) && req.elim false work)) := by
  have eq : (same (fieldPin false) (fieldPin true) (List.finRange (F p))).eval
      (wires V m z blank free req work) = true ↔ free = blank := by
    rw [same_all]
    change privateCode p blank = privateCode p free ↔ _
    rw [(privateCode p).injective.eq_iff,eq_comm]
  apply Bool.eq_iff_iff.mpr
  rw [circuit,Bennett.Formula.eval,Bennett.Bin.eval,mark_ok,Bennett.Formula.eval,Bennett.Bin.eval,Bool.or_eq_true,
    Bool.and_eq_true,eq,anyOf_eval]
  cases req <;> simp [readBit,Bennett.Formula.eval,Bennett.Bin.eval,wires,workPin]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.PackedDetector
