import Selector.GaussianSeed

/-! # The normal-form DLWE convention
The shift proof uses tapes ordered as (error, negative secret). Changing
the sign of the second half preserves the rounded Gaussian product law.
This equality applies to any randomized test, without a symmetry condition
on the test itself. -/
open Frodo.Algebraic Frodo.Security
open GHS25.Selector.Shift.Frodo
open scoped Classical GHS25.Selector.Shift.Frodo
namespace Frodo.Security.Gaussian
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 900000

variable {D n : ℕ}
private def flipSecret (x : Tape ℤ n) : Tape ℤ n :=
  fun i => if i.val < n then x i else -x i

private def flipEquiv (n : ℕ) : Tape ℤ n ≃ Tape ℤ n :=
  let twice : Function.Involutive (flipSecret (n:=n)) := by
    intro x
    funext i
    unfold flipSecret
    split <;> simp
  ⟨flipSecret, flipSecret, twice, twice⟩

/-- The first n entries give e, the last n give s. -/
def normalColumn (A : Design (Residue D) n) (x : Tape ℤ n) : PKE.Vec D n :=
  fun i => (∑ j, A i j * ((right x j : ℤ) : Residue D)) + ((left x i : ℤ) : Residue D)

private theorem flip_column (A : Design (Residue D) n) (x : Tape ℤ n) :
    column id A (flipEquiv n x) = normalColumn A x := by
  funext i
  change response A (fun k => ((flipSecret x k : ℤ) : Residue D)) i = _
  simp [response, left, right, normalColumn, flipSecret, i.isLt]

theorem normal_gap (T : Design (Residue D) n → PKE.Vec D n → ℝ) :
    decisionGap (column id) T bin = decisionGap normalColumn T bin := by
  have mass (x : Tape ℤ n) (i) : bin (flipEquiv n x i) = bin (x i) := by
    change bin (flipSecret x i) = _
    unfold flipSecret
    split
    · rfl
    · exact bin_neg _
  have eq : prob (n+n) (kernel (column id) T) bin = prob (n+n) (kernel normalColumn T) bin := by
    unfold prob
    rw [← (flipEquiv n).tsum_eq]
    simp only [kernel, flip_column, mass]
  rw [decisionGap, decisionGap, eq]

end
end Frodo.Security.Gaussian
