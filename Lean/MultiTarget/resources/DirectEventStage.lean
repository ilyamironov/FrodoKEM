import DirectEventRecord
import DirectEventBits

/-! One Boolean layer initializes the counters and cursor state, and
reads precisely the relevant records from the packed physical history.
Its only other inputs are the port bits. -/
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

abbrev Input (p : Profile) (w u c n : ℕ) :=
  PortBit p w u c ⊕ Fin (n * Physical.entryWidth p w)

def packed (a : PortBit p w u c → Bool) (e : Physical.Entry p w) (x : Physical.Label p w n) :
    Input p w u c n → Bool :=
  Sum.elim a (Physical.records e n x)

namespace Record

def neq (e : Physical.Entry p w) (i : Fin n) (t : Tag p) (z : Parts p) :
    Expr (Input p w u c n) :=
  .lut (fun b _ _ => decide ((code (compress e) z ^^ b) ≠ code t z))
    (.var (.inr (finProdFinEquiv (i,project w z)))) (.bit false) (.bit false)

def check (e : Physical.Entry p w) (i : ℕ) (t : Option (Tag p)) :
    Expr (Input p w u c n) :=
  if h : i < n then
    match t with
    | none => .bit false
    | some v => eqBit (anyOf (neq e ⟨i,h⟩ v)) false
  else .bit (decide (t = none))

variable (a : PortBit p w u c → Bool) (e : Physical.Entry p w) (x : Physical.Label p w n)

theorem differs (i : Fin n) (v : Tag p) :
    (anyOf (neq e i v)).eval (packed a e x) = true ↔
      compress (Physical.history e n x i.val) ≠ v := by
  rw [any_eval,← code_inj.ne_iff,← read_eq x e i,Function.ne_iff]
  apply exists_congr
  intro z
  exact decide_eq_true_iff

theorem check_ok (i : ℕ) (t : Option (Tag p)) :
    (check e i t).eval (packed a e x) = decide ((tags n x)[i]? = t) := by
  unfold check
  split
  next h =>
    rw [tag_read x e ⟨i,h⟩]
    cases t with
    | none => simp [Expr.eval]
    | some v =>
      apply Bool.eq_iff_iff.mpr
      simp only [eqBit,Expr.eval,decide_eq_true_eq,Option.some.injEq,
        ← Bool.not_eq_true,differs,not_not]
  next h =>
    rw [List.getElem?_eq_none (by rw [tags_length];omega)]
    simp [Expr.eval,eq_comm]

def checkCost (p : Profile) := Fintype.card (Parts p) * 2 + 1

theorem check_size (i : ℕ) (t : Option (Tag p)) :
    (check (n:=n) (u:=u) (c:=c) e i t).size ≤ checkCost p := by
  unfold check
  split
  next h =>
    cases t with
    | none => exact Nat.zero_le _
    | some v =>
      simp only [eqBit,Expr.size,add_zero]
      exact Nat.add_le_add_right (any_size _ (d:=1) (fun _ => le_rfl)) _
  next => exact Nat.zero_le _
end Record

variable [NeZero u]

def prepare (e : Physical.Entry p w) (i : Option ℕ) :
    Cell p w u c k → Expr (Input p w u c n)
  | .port j => .var (.inl j)
  | .tag j t => Record.check e j.val t
  | y => .bit (value (fun _ => false) (initial p w u c i []) y)

theorem prepare_eval (a : PortBit p w u c → Bool) (e : Physical.Entry p w)
    (i : Option ℕ) (x : Physical.Label p w n) :
    (fun j : Cell p w u c k => (prepare e i j).eval (packed a e x)) =
      value a (initial p w u c i (tags n x)) := by
  funext j
  cases j with
  | tag j t => exact Record.check_ok a e x j.val t
  | _ => rfl

theorem prepare_size (e : Physical.Entry p w) (i : Option ℕ) (j : Cell p w u c k) :
    (prepare (n:=n) e i j).size ≤ Record.checkCost p := by
  cases j with
  | tag j t => exact Record.check_size e j.val t
  | _ => exact Nat.zero_le _

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
