import FO.Bank
import FO.TreeCompile

/-! Each simulated step on finite tapes. The external-oracle lowering of
these semantics is proved separately. -/
noncomputable section
open scoped Classical
namespace FO.Poly
variable {M R C K W : Type} [LinearOrder M] [Fintype R] [DecidableEq C]

def bankG (q : ℕ) (test : M → Prop) (g : M → R) (a : Probe M R W)
    (u : State M R W q) : State M R W q :=
  let A := gAddr test a
  bankRot A (bankRead a.withBlank
    (fun t x => if test x then some (g x) else findKey x (unpack t)) (bankRot A u))

def bankAnswer (q : ℕ) (E : M → R → C) (c0 : C) (H : M → K)
    (t : Tape M R q) (c : C) : Option K := (route E c0 c t).map H

def bankGate [Fintype W] (q : ℕ) (E : M → R → C) (c0 : C) (g : M → R) (H : M → K) :
    Gate M R C K W → State M R W q → State M R W q
  | .localOp A _ => bankRow A
  | .coins a => bankG q (fun x => E x (g x) = c0) g a
  | .hash a => bankRow (readW a H)
  | .decap a => bankRead a (bankAnswer q E c0 H)

end FO.Poly
