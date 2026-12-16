import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
open scoped BigOperators Classical
namespace FO
variable {I M R C W : Type}
abbrev Vec (I : Type) := I → ℝ
abbrev DB (M R : Type) := M → Option R
abbrev St (M R W : Type) := Vec (DB M R × W)
def mass [Fintype I] (u : Vec I) : ℝ := ∑ i, (u i)^2
def mag [Fintype I] (u : Vec I) : ℝ := Real.sqrt (mass u)
def cut (p : I → Prop) (u : Vec I) : Vec I := fun i => if p i then u i else 0
def avg [Fintype I] (u : Vec I) : ℝ := (∑ i, u i) / Fintype.card I
def frac [Fintype I] (p : I → Prop) : ℝ := avg (fun i => if p i then 1 else 0)
def bad (E : M → R → C) (D : C → Option M) (d : DB M R) : Prop :=
  ∃ x r, d x = some r ∧ D (E x r) ≠ some x
def hit (E : M → R → C) (c : C) (d : DB M R) (x : M) : Prop :=
  ∃ r, d x = some r ∧ E x r = c
/-- A fixed public order on the message alphabet. On finite alphabets this
is simply a choice of enumeration, independent of all oracle tables. -/
theorem msgOrder (M : Type) : WellFounded (@WellOrderingRel M) :=
  WellOrderingRel.isWellOrder.wf

def firstHit (E : M → R → C) (c : C) (d : DB M R) (h : ∃ x, hit E c d x) : M :=
  (msgOrder M).min {x | hit E c d x} h

lemma firstHit_spec (E : M → R → C) (c : C) (d : DB M R) (h : ∃ x, hit E c d x) :
    hit E c d (firstHit E c d h) :=
  (msgOrder M).min_mem {x | hit E c d x} h

def lookup (E : M → R → C) (c : C) (d : DB M R) : Option M :=
  if h : ∃ x, hit E c d x then some (firstHit E c d h) else none
def tilt [Fintype R] : Vec (Option R)
  | none => 1
  | some _ => -(Real.sqrt (Fintype.card R))⁻¹
def reflectCell [Fintype R] (u : Vec (Option R)) : Vec (Option R) :=
  fun i => u i - tilt i * (∑ j, tilt j * u j)
def rot [Fintype R] [DecidableEq M] (a : W → Option M) (u : St M R W) : St M R W :=
  fun ⟨d,w⟩ => match a w with
  | none => u (d,w)
  | some x => reflectCell (fun r => u (Function.update d x r,w)) (d x)
def blank (u : Vec W) : St M R W :=
  fun ⟨d,w⟩ => if d = fun _ => none then u w else 0
def Iso [Fintype I] (A : Vec I → Vec I) : Prop :=
  (∀ u v, A (u - v) = A u - A v) ∧ (∀ u, mass (A u) = mass u)
end FO
