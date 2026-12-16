import Selector.CertCos
import Selector.CertLagData

/-! Finite upper bounds on magnitudes, in units of 10⁻⁹. The numbers
generated during elaboration are witnesses only. Every inequality is
checked independently by kernel reduction below. -/
namespace Frodo.Security.Figure5Matching.Cert640

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => sumZ f k + f k

/-- Rounding each nonnegative lag coefficient down can lose at most
one unit times the scale, regardless of the sign of the cosine. -/
def squareHi (t x : ℕ) : ℤ :=
  sumZ (fun l => (lag x l : ℤ) * cosHi (l*x*t) + scale) 25

private def data : ℕ := by
  run_tac
    let mut a := 0
    for t in [0:64] do
      for x in [0:13] do
        let v := Nat.sqrt (squareHi t x).toNat + 1
        a := a + (v <<< (32*(13*t+x)))
    Lean.Elab.Tactic.closeMainGoal `data (Lean.mkRawNatLit a)

/-- Beyond frequency 63 it suffices to bound the magnitude at x = 1.
For all other x use the frequency-zero upper bound. -/
def row (t x : ℕ) : ℕ :=
  if t < 64 then (data >>> (32*(13*t+x))) % 2^32
  else if x = 1 then 880000000 else (data >>> (32*x)) % 2^32

def squareOK (t x : ℕ) : Bool :=
  decide (squareHi t x ≤ (row t x : ℤ)^2)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem near_squares : ∀ t : Fin 64, ∀ x : Fin 13, squareOK t.val x.val = true := by
  decide +kernel

theorem far_squares : ∀ k : Fin 961, squareOK (k.val+64) 1 = true := by
  decide +kernel

end Frodo.Security.Figure5Matching.Cert640
