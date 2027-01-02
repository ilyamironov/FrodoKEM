import MarkBudget

/-! The closed polynomial is an upper bound, not an estimate of the
minimum cost. These examples expose the large cost of expanding arithmetic
subexpressions into a formula rather than sharing their results. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Frodo.KEM
set_option maxHeartbeats 480000
set_option maxRecDepth 5800

theorem quadratic (p : Profile) (u : ℕ) :
    gates p u = 156*(sameBound p+2)*u^2 +
      156*(askBound p+sameBound p+bodyBound p+5)*u + 234 := by
  unfold gates nodes
  ring

namespace Examples

private theorem ceil_log {n k : ℕ} (hl : 2^k < n) (hh : n ≤ 2^(k+1)) :
    Nat.clog 2 n = k+1 :=
  Nat.le_antisymm (Nat.clog_le_of_le_pow hh)
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hl)

private theorem scale (p : Profile) (h : ℕ) (hc : Nat.clog 2 p.n = h) :
    Word.dotBound p.d p.n noiseBound 0 =
    2^h * Nat.choose (p.d-1+h) h *
      ((Nat.choose (2*p.d) p.d-1)*(noiseBound+0+2)+1) - 1 := by
  rw [Word.dotBound,Word.balancedBound,Word.mulBound,hc]

theorem standard640 (u : ℕ) :
    gates ⟨.l640,.standard,.shake⟩ u =
      40404*u^2 + 4357048004333667895366994522916*u + 234 := by
  let p : Profile := ⟨.l640,.standard,.shake⟩
  have log : Nat.clog 2 p.n = 10 := ceil_log (k:=9) (by decide) (by decide)
  have cost : 156*(askBound p+sameBound p+bodyBound p+5) =
      4357048004333667895366994522916 := by
    simp only [bodyBound,leftBound,rightBound,finalCoordBound,coordBound,scale p 10 log]
    rw [Nat.choose_eq_factorial_div_factorial (show 10 ≤ p.d-1+10 by decide),
        Nat.choose_eq_factorial_div_factorial (show p.d ≤ 2*p.d by decide)]
    decide
  rw [quadratic,cost]
  rfl

theorem standard976 (u : ℕ) :
    gates ⟨.l976,.standard,.shake⟩ u =
      60372*u^2 + 46507793095838627554341176051748*u + 234 := by
  let p : Profile := ⟨.l976,.standard,.shake⟩
  have log : Nat.clog 2 p.n = 10 := ceil_log (k:=9) (by decide) (by decide)
  have cost : 156*(askBound p+sameBound p+bodyBound p+5) =
      46507793095838627554341176051748 := by
    simp only [bodyBound,leftBound,rightBound,finalCoordBound,coordBound,scale p 10 log]
    rw [Nat.choose_eq_factorial_div_factorial (show 10 ≤ p.d-1+10 by decide),
        Nat.choose_eq_factorial_div_factorial (show p.d ≤ 2*p.d by decide)]
    decide
  rw [quadratic,cost]
  rfl

theorem standard1344 (u : ℕ) :
    gates ⟨.l1344,.standard,.shake⟩ u =
      80340*u^2 + 293140029210134379621577825322532*u + 234 := by
  let p : Profile := ⟨.l1344,.standard,.shake⟩
  have log : Nat.clog 2 p.n = 11 := ceil_log (k:=10) (by decide) (by decide)
  have cost : 156*(askBound p+sameBound p+bodyBound p+5) =
      293140029210134379621577825322532 := by
    simp only [bodyBound,leftBound,rightBound,finalCoordBound,coordBound,scale p 11 log]
    rw [Nat.choose_eq_factorial_div_factorial (show 11 ≤ p.d-1+11 by decide),
        Nat.choose_eq_factorial_div_factorial (show p.d ≤ 2*p.d by decide)]
    decide
  rw [quadratic,cost]
  rfl

end Examples
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
