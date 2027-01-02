import Polynomial

/-! Route one of two equal-length words into a separate address register.
For each bit use one CNOT and two Toffolis. All controls are read-only.
The inverse sequence works for arbitrary contents of the destination. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitMux

abbrev Word (m : ℕ) := Fin m → Bool

inductive Gate | left | leftIf | rightIf

def forward : List Gate := [.left, .leftIf, .rightIf]
def back : List Gate := forward.reverse

def applyOne (tag l r z : Bool) : Gate → Bool
  | .left => z ^^ l
  | .leftIf => z ^^ (tag && l)
  | .rightIf => z ^^ (tag && r)

def bit (g : List Gate) (tag l r z : Bool) := g.foldl (applyOne tag l r) z

theorem bit_ok (tag l r z : Bool) :
    bit forward tag l r z = (z ^^ (if tag then r else l)) ∧
      bit back tag l r (bit forward tag l r z) = z := by
  cases tag <;> cases l <;> cases r <;> cases z <;> decide

variable {m : ℕ}

def run (g : List Gate) (tag : Bool) (l r z : Word m) :=
  fun i : Fin m => bit g tag (l i) (r i) (z i)

def price (m : ℕ) := forward.length*m + back.length*m

theorem route (tag : Bool) (l r : Word m) :
    let y := run forward tag l r (fun _ => false)
    y = (if tag then r else l) ∧
      run back tag l r y = (fun _ => false) ∧ price m = 6*m := by
  intro y
  refine ⟨?_,?_,?_⟩
  · funext i
    simp only [y,run,(bit_ok _ _ _ _).1,Bool.false_xor]
    cases tag <;> rfl
  · funext i
    exact (bit_ok tag (l i) (r i) false).2
  · change 3*m + 3*m = 6*m
    omega

end Frodo.Security.SeedOnly.UniformGate.BitMux
