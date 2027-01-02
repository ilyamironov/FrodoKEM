import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic

/-! A reversible subalphabet with literal header controls. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Reg (H : Type) (n : ℕ) := H × Word n
def put (x : Word n) (i : Fin n) (b : Bool) := Function.update x i (x i ^^ b)

@[simp] theorem put_here (x : Word n) (i : Fin n) (b : Bool) : put x i b i = (x i ^^ b) := by
  simp [put]

theorem other (x : Word n) {i j : Fin n} (b : Bool) (h : j ≠ i) : put x i b j = x j :=
  Function.update_of_ne h _ _

@[simp] theorem put_off (x : Word n) (i : Fin n) : put x i false = x := by simp [put]

@[simp] theorem put_put (x : Word n) (i : Fin n) (a b : Bool) :
    put (put x i a) i b = put x i (a ^^ b) := by simp [put]

theorem commute (x : Word n) {i j : Fin n} (h : i ≠ j) (a b : Bool) :
    put (put x i a) j b = put (put x j b) i a := by
  funext l
  by_cases e : l = i
  · subst l
    rw [other _ _ h,put_here,put_here,other _ _ h]
  by_cases f : l = j
  · subst l
    rw [put_here,other _ _ h.symm,other _ _ h.symm,put_here]
  rw [other _ _ f,other _ _ e,other _ _ e,other _ _ f]


inductive Atom (H : Type) (n : ℕ)
  | cx (i t : Fin n)
  | ccx (i j t : Fin n)
  | read (v : H) (t : Fin n)
  | swap (v w : H) (i : Fin n)

variable [DecidableEq H]

def act : Atom H n → Reg H n → Reg H n
  | .cx i j, (u,x) => if i ≠ j then (u,put x j (x i)) else (u,x)
  | .ccx i j k, (u,x) =>
    if i ≠ k ∧ j ≠ k ∧ i ≠ j then (u,put x k (x i && x j)) else (u,x)
  | .read v i, (u,x) => (u,put x i (decide (u = v)))
  | .swap v w i, (u,x) => ((if x i then Equiv.swap v w u else u),x)

def run (l : List (Atom H n)) (x : Reg H n) := l.foldl (fun r g => act g r) x

def Runs (l : List (Atom H n)) (x y : Reg H n) := run l x = y

theorem Runs.join {l r : List (Atom H n)} {x y z : Reg H n}
    (f : Runs l x y) (g : Runs r y z) : Runs (l++r) x z := by
  unfold Runs run at *
  rw [List.foldl_append,f,g]

theorem stay (x : Reg H n) : Runs [] x x := rfl

theorem cx (u : H) (x : Word n) {i j : Fin n} (h : i ≠ j) :
    Runs [.cx i j] (u,x) (u,put x j (x i)) := by simp [Runs,run,act,h]

theorem ccx (u : H) (x : Word n) {i j k : Fin n}
    (hi : i ≠ k) (hj : j ≠ k) (d : i ≠ j) :
    Runs [.ccx i j k] (u,x) (u,put x k (x i && x j)) := by simp [Runs,run,act,hi,hj,d]

theorem read (u v : H) (x : Word n) (i : Fin n) :
    Runs [.read v i] (u,x) (u,put x i (decide (u=v))) := rfl

theorem swap (u v w : H) (x : Word n) (i : Fin n) :
    Runs [.swap v w i] (u,x) ((if x i then Equiv.swap v w u else u),x) := rfl

def check (H : Type) (en i t : Fin n) (b : Bool) : List (Atom H n) :=
  [.ccx en i t] ++ (if b then [] else [.cx en t])

theorem check_run (u : H) (x : Word n) {en i t : Fin n} (b : Bool)
    (ha : en ≠ t) (hb : i ≠ t) (hc : en ≠ i) :
    Runs (check H en i t b) (u,x) (u,put x t (x en && decide (x i=b))) := by
  have h := ccx u x ha hb hc
  cases b
  · have g := h.join (cx u _ ha)
    rw [other _ _ ha,put_put] at g
    have eq : ((x en && x i) ^^ x en) = (x en && decide (x i=false)) := by
      cases x en <;> cases x i <;> decide
    rw [eq] at g
    exact g
  · simp only [Bool.decide_eq_true]
    exact h

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
