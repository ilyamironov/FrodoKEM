import Polynomial
import Mathlib.Data.Nat.Log

/-! Resource envelopes for the indexed classical simulator. We allow all
widths and the primitive encryption costs to vary with the input size. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Frodo.Security.Simulation

/-- Source time, user initialization, local work on each action, cache
work, and the cost of encrypting for the owners of each digest. -/
def time (src u a g mult U B H D W Z E : ℕ) :=
  src + u*(5*D+16) + a*(64+10*U+12*B+20*H+3*D) +
    (5*W+8+12*Z)*(5*a+u+1) + 1 + g*mult*(5*B+H+8+E)

/-- The encryption scratch space F is reused across owners and calls.
The match index retains references to cache keys. Reserve room for both the trie and the key bits. -/
def space (src u a g mult U B H D W Z F : ℕ) :=
  src + u*(D+4+Z) + a*(U+B+H+3) + (W+1+W+5*Z)*(5*a+u+1) +
    g*mult*(B+1) + F + 4*(W+U+B+H+D+Z+1)

variable {src u a g mult U B H D W Z E F : ℕ → ℕ}

theorem userWidth_poly (hu : Poly u) : Poly (fun n => Nat.clog 2 (u n)) :=
  hu.of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem time_poly (hsrc : Poly src) (hu : Poly u) (ha : Poly a) (hg : Poly g)
    (hmult : Poly mult) (hU : Poly U) (hB : Poly B) (hH : Poly H) (hD : Poly D)
    (hW : Poly W) (hZ : Poly Z) (hE : Poly E) :
    Poly (fun n => time (src n) (u n) (a n) (g n) (mult n)
      (U n) (B n) (H n) (D n) (W n) (Z n) (E n)) := by
  have setup := hu.mul (((Poly.const 5).mul hD).add (Poly.const 16))
  have perAction := ((((Poly.const 64).add ((Poly.const 10).mul hU)).add
    ((Poly.const 12).mul hB)).add ((Poly.const 20).mul hH)).add ((Poly.const 3).mul hD)
  have accesses := (((Poly.const 5).mul ha).add hu).add (Poly.const 1)
  have cache := ((((Poly.const 5).mul hW).add (Poly.const 8)).add
    ((Poly.const 12).mul hZ)).mul accesses
  have perOwner := ((((Poly.const 5).mul hB).add hH).add (Poly.const 8)).add hE
  exact ((((hsrc.add setup).add (ha.mul perAction)).add cache).add (Poly.const 1)).add
    ((hg.mul hmult).mul perOwner)

theorem space_poly (hsrc : Poly src) (hu : Poly u) (ha : Poly a) (hg : Poly g)
    (hmult : Poly mult) (hU : Poly U) (hB : Poly B) (hH : Poly H) (hD : Poly D)
    (hW : Poly W) (hZ : Poly Z) (hF : Poly F) :
    Poly (fun n => space (src n) (u n) (a n) (g n) (mult n)
      (U n) (B n) (H n) (D n) (W n) (Z n) (F n)) := by
  have setup := hu.mul ((hD.add (Poly.const 4)).add hZ)
  have indices := ha.mul (((hU.add hB).add hH).add (Poly.const 3))
  have accesses := (((Poly.const 5).mul ha).add hu).add (Poly.const 1)
  have cache := (((hW.add (Poly.const 1)).add hW).add ((Poly.const 5).mul hZ)).mul accesses
  have replay := (hg.mul hmult).mul (hB.add (Poly.const 1))
  have buffers := (Poly.const 4).mul
    ((((((hW.add hU).add hB).add hH).add hD).add hZ).add (Poly.const 1))
  exact (((((hsrc.add setup).add indices).add cache).add replay).add hF).add buffers

end Frodo.Security.Figure5Matching.Resources.Indexed
