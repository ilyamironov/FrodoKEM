import FO.Circuit
import FO.Read

/-!
# The converse at the oracle interface

The reduction keeps one seed throughout the interaction. The fallback function
is a separate hash domain. The identities below hold pointwise in that function
and the seed, including for repeated queries. Both answers refuse the challenge.
-/
noncomputable section
open scoped Classical
namespace FO
variable {M R C K W S : Type}

def implicitAns (E : M → R → C) (D : C → Option M) (c0 : C)
    (g : M → R) (H : M → K) (F : S × C → K) (seed : S) (c : C) : Option K :=
  if c = c0 then none else
    if ∃ x, D c = some x ∧ E x (g x) = c then (D c).map H else some (F (seed,c))

def wrap (c0 : C) (seed : S) (F : S × C → K) (answer : C → Option K) (c : C) :
    Option K := if c = c0 then none else some ((answer c).getD (F (seed,c)))

/-- For a classical query, just fill in an explicit failure using the fallback. -/
lemma implicit_of_explicit (E : M → R → C) (D : C → Option M) (c0 : C)
    (g : M → R) (H : M → K) (F : S × C → K) (seed : S) :
    implicitAns E D c0 g H F seed = wrap c0 seed F (explicitAns E D c0 g H) := by
  funext c
  by_cases hc : c = c0
  · simp [implicitAns, wrap, hc]
  simp only [implicitAns, wrap, explicitAns, ite_eq_right hc]
  split
  next h =>
    obtain ⟨x, hx, _⟩ := h
    rw [hx]
    rfl
  next => rfl

namespace Reverse

/-- Swap the explicit response with the distinguished blank in scratch. -/
def load (a : Probe C (Option K) W) : Probe C (Option K) (Option K × W) where
  addr z := a.addr z.2
  act k := (Equiv.swap none k).prodCongr (Equiv.refl W)
  fixed _ _ := rfl

def reply (a : Probe C (Option K) W) (c0 : C) (seed : S) :
    Probe (S × C) K (Option K × W) where
  addr z := (seed, a.addr z.2)
  act y := Equiv.prodCongrRight fun v =>
    a.pullback (fun c => if c = c0 then none else some (v.getD y))
  fixed _ _ := congrArg (Prod.mk seed) (a.fixed _ _)

def clean (u : Vec W) : Vec (Option K × W) :=
  fun z => if z.1 = none then u z.2 else 0

/-- A coherent implementation of a single implicit query with two explicit
calls and one fallback call. The returned scratch register is blank. -/
lemma simulate (a : Probe C (Option K) W) (E : M → R → C) (D : C → Option M)
    (c0 : C) (g : M → R) (H : M → K) (F : S × C → K) (seed : S) (u : Vec W) :
    let L := readW (load a) (explicitAns E D c0 g H)
    L (readW (reply a c0 seed) F (L (clean u))) =
      clean (readW a (implicitAns E D c0 g H F seed) u) := by
  rw [implicit_of_explicit]
  let A := explicitAns E D c0 g H
  funext ⟨v,w⟩
  let k := A (a.addr w)
  let y := if a.addr w = c0 then none else
    some ((Equiv.swap none k v).getD (F (seed, a.addr w)))
  change (if Equiv.swap none (A (a.addr (a.act y w))) (Equiv.swap none k v) = none
          then u (a.act y w) else 0) =
    (if v = none then u (a.act (wrap c0 seed F A (a.addr w)) w) else 0)
  rw [a.fixed]
  change (if Equiv.swap none k (Equiv.swap none k v) = none
          then u (a.act y w) else 0) = _
  rw [Equiv.swap_apply_self]
  by_cases hv : v = none
  · simp [hv, y, k, wrap]
  · simp only [ite_eq_right hv]

end Reverse
end FO
