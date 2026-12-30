import IndexEncryptionOps

/-! Reversible comparison with a public threshold. Starting with the low
bit, keep a one-bit comparison result for each prefix. Write the final
result into the control of a target circuit and undo the entire ladder.
All shifts below drop a wire of a statically known input. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile Algebraic
open Frodo.KEM (Profile)
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
variable {d n : ℕ}

namespace Threshold
abbrev Bank (n : ℕ) := Fin n → Bool
def clear (n : ℕ) : Bank n := fun _ => false

/-- One Toffoli, with two additional CNOTs for a zero threshold bit. -/
def rung (t x old dst : Bool) :=
  if t then dst ^^ (x && old) else dst ^^ x ^^ old ^^ (x && old)

def rungGates (t : Bool) := if t then 1 else 3

theorem rung_twice (t x old dst : Bool) : rung t x old (rung t x old dst) = dst := by
  cases t <;> cases x <;> cases old <;> cases dst <;> rfl

/-- If all the higher bits agree, keep the decision from the low bits. -/
def outcome (t x : ℕ) (old : Bool) := if t = x then old else decide (t < x)

theorem outcome_step (t x : ℕ) (old : Bool) :
    outcome (t/2) (x/2) (rung (t.testBit 0) (x.testBit 0) old false) = outcome t x old := by
  simp only [outcome,rung,Nat.testBit_zero]
  by_cases a : t%2 = 1 <;> by_cases b : x%2 = 1 <;> cases old <;>
    apply Bool.eq_iff_iff.mpr <;> simp [a,b] <;> omega

/-- The callback operates on the output word, leaving the final control
untouched. The count is the number of gates in the two ladder traversals. -/
def ladder (f : Bool → BitVec d → BitVec d) : (n : ℕ) → ℕ → ℕ → Bool →
    Bank n → BitVec d → BitVec d × Bank n × ℕ
  | 0, _, _, old, tmp, z => (f old z,tmp,0)
  | n+1, t, x, old, tmp, z =>
    let a := t.testBit 0
    let b := x.testBit 0
    let v := rung a b old (tmp 0)
    let r := ladder f n (t/2) (x/2) v (Fin.tail tmp) z
    (r.1, Fin.cons (rung a b old v) r.2.1, rungGates a + r.2.2 + rungGates a)

def price : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => rungGates (t.testBit 0) + price n (t/2) + rungGates (t.testBit 0)

theorem price_le (n t : ℕ) : price n t ≤ 6*n := by
  induction n generalizing t with
  | zero => simp [price]
  | succ n ih =>
    have := ih (t/2)
    rw [price]
    unfold rungGates
    split <;> omega

theorem ladder_clean (f : Bool → BitVec d → BitVec d) (n t x : ℕ) (old : Bool)
    (z : BitVec d) (ht : t < 2^n) (hx : x < 2^n) :
    ladder f n t x old (clear n) z = (f (outcome t x old) z, clear n, price n t) := by
  induction n generalizing t x old with
  | zero =>
    have : t = x := by simp only [pow_zero] at *; omega
    simp [ladder,price,outcome,this]
  | succ n ih =>
    rw [pow_succ] at ht hx
    have tail : Fin.tail (clear (n+1)) = clear n := rfl
    have zero : clear (n+1) 0 = false := rfl
    rw [ladder,tail,zero,ih _ _ _ (by omega) (by omega)]
    simp only [rung_twice,outcome_step,price]
    exact congrArg (fun q => (f (outcome t x old) z,q,price (n+1) t))
      (Fin.cons_self_tail (clear (n+1)))

end Threshold

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
