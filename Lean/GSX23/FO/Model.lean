import FO.Norm

/-!
Finite real-amplitude query circuits. A workspace includes input, answer, output
and any private registers. An oracle call is specified in the inverse-permutation
(pullback) convention. The answer action does not modify the query address.
-/
noncomputable section
open scoped Classical
namespace FO
variable {M R C K W X Y : Type}

structure Probe (X Y W : Type) where
  addr : W → X
  act : Y → Equiv.Perm W
  fixed : ∀ y w, addr (act y w) = addr w

def readW (a : Probe X Y W) (f : X → Y) (u : Vec W) : Vec W :=
  fun w => u (a.act (f (a.addr w)) w)

def row (A : Vec W → Vec W) (u : St M R W) : St M R W :=
  fun z => A (fun w => u (z.1,w)) z.2

def readDB (a : Probe X Y W) (f : DB M R → X → Y) (u : St M R W) : St M R W :=
  fun z => u (z.1, a.act (f z.1 (a.addr z.2)) z.2)

def dirty (E : M → R → C) (D : C → Option M) (m : M) (z : DB M R × W) : Prop :=
  z.1 m ≠ none ∨ bad E D z.1

/-- Extension used only on a decompressed blank label. -/
def Probe.withBlank (a : Probe X Y W) : Probe X (Option Y) W where
  addr := a.addr
  act v := v.elim (Equiv.refl _) a.act
  fixed v w := by cases v with
    | none => rfl
    | some y => exact a.fixed y w

def gAddr (test : M → Prop) (a : Probe M R W) (w : W) : Option M :=
  if test (a.addr w) then none else some (a.addr w)

def gOp [Fintype R] [DecidableEq M] (test : M → Prop) (g : M → R)
    (a : Probe M R W) (u : St M R W) : St M R W :=
  let A := gAddr test a
  rot A (readDB a.withBlank (fun d x => if test x then some (g x) else d x) (rot A u))

def cand (D : C → Option M) (m : M) (c0 c : C) : Option M :=
  if c = c0 ∨ D c = some m then none else D c

def accept (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (d : DB M R) (c : C) : Prop := ∃ x, cand D m c0 c = some x ∧ hit E c d x

def secret (E : M → R → C) (D : C → Option M) (m : M) (c0 : C) (H : M → K)
    (d : DB M R) (c : C) : Option K :=
  if accept E D m c0 d c then (D c).map H else none

def publicAns (E : M → R → C) (c0 : C) (H : M → K)
    (d : DB M R) (c : C) : Option K :=
  if c = c0 then none else (lookup E c d).map H

def dAddr (D : C → Option M) (m : M) (c0 : C) (a : Probe C (Option K) W) (w : W) :=
  cand D m c0 (a.addr w)

def dOp [Fintype R] [DecidableEq M] (E : M → R → C) (D : C → Option M) (m : M)
    (c0 : C) (H : M → K) (a : Probe C (Option K) W) (u : St M R W) : St M R W :=
  let A := dAddr D m c0 a
  rot A (readDB a (secret E D m c0 H) (rot A u))

end FO
