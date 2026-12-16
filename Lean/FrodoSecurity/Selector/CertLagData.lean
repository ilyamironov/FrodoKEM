import Selector.CertLag

/-! Round the tilted lag coefficients down to a grid of step 10⁻⁹.
The integer computed at elaboration is a witness. CertLagTable checks
all 325 slots independently by cross-multiplication in the kernel. -/
namespace Frodo.Security.Figure5Matching.Cert640

private def lagTable : ℕ := by
  run_tac
    let mut data := 0
    for x in [0:13] do
      for l in [0:25] do
        let v := lagNum x l * scale / lagDen x
        data := data + (v <<< (32*(25*x+l)))
    Lean.Elab.Tactic.closeMainGoal `lagTable (Lean.mkRawNatLit data)

/-- Absolute coefficient for lag l, rounded down in units of 1/scale. -/
def lag (x l : ℕ) : ℕ := (lagTable >>> (32*(25*x+l))) % 2^32

end Frodo.Security.Figure5Matching.Cert640
