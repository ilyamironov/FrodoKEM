import FO.Scan
import FO.Model

noncomputable section
namespace FO.Poly

abbrev Tape (M R : Type) (q : ℕ) := Fin q → Option (M × R)
abbrev Box (M R : Type) (q : ℕ) := Tape M R q × Option R
abbrev Bank (M R : Type) (q : ℕ) := Box M R q × Box M R q
abbrev State (M R W : Type) (q : ℕ) := Vec (Bank M R q × W)

variable {M R C W X Y : Type} {q : ℕ}
def pack (q : ℕ) (l : List (M × R)) : Tape M R q := fun i => l[i.val]?
def unpack (t : Tape M R q) : List (M × R) := (List.ofFn t).filterMap id
def zeroBox (M R : Type) (q : ℕ) : Box M R q := (fun _ => none, none)
def swapFn [LinearOrder M] (x : M) (b : Box M R q) : Box M R q :=
  (pack q (alter x b.2 (unpack b.1)), findKey x (unpack b.1))
def route [DecidableEq C] (E : M → R → C) (c0 c : C) (t : Tape M R q) : Option M :=
  if c = c0 then none else firstMatch E c (unpack t)

open scoped Classical in
def mix (v b : Box M R q) : Box M R q :=
  (fun i => Equiv.swap none (v.1 i) (b.1 i), Equiv.swap none v.2 b.2)

def addScratch [LinearOrder M] (x : M) (z : Bank M R q) : Bank M R q :=
  (z.1, mix (swapFn x z.1) z.2)
def exchange [LinearOrder M] (x : M) (z : Bank M R q) : Bank M R q :=
  addScratch x (addScratch x z).swap

def workCell (z : Bank M R q) (r : Option R) : Bank M R q :=
  ((z.1.1,r),z.2)
def bankRot [LinearOrder M] [Fintype R] (a : W → Option M)
    (u : State M R W q) : State M R W q := fun ⟨z,w⟩ =>
  match a w with
  | none => u (z,w)
  | some x =>
    let b := exchange x z
    reflectCell (fun r => u (exchange x (workCell b r), w)) b.1.2

def bankRead (a : Probe X Y W) (f : Tape M R q → X → Y)
    (u : State M R W q) : State M R W q :=
  fun z => u (z.1, a.act (f z.1.1.1 (a.addr z.2)) z.2)
def bankRow (A : Vec W → Vec W) (u : State M R W q) : State M R W q :=
  fun z => A (fun w => u (z.1,w)) z.2

end FO.Poly
