import Selector.FigureKeyLawSlots

/-! Exact Frodo-640 parameters used by the frequency proof. The sampler
is the same for both public matrix generators. -/
namespace Frodo.Security.Figure5Matching.Cert640
open Frodo.Algebraic

def prof : Frodo.KEM.Profile := ⟨.l640, .standard, .shake⟩
abbrev X := Residue 15
noncomputable def χ : GHS25.Selector.Shift.Law X := wordLaw prof

def cnt (i : ℕ) : ℕ :=
  [9288, 8720, 7216, 5264, 3384, 1918, 958, 422, 164, 56, 17, 4, 1][i]?.getD 0

def ix (i : ℕ) : ℤ := (i:ℤ) - 12
def grid : ℕ := 2048
def scale : ℕ := 1000000000
noncomputable def tilt : ℝ := 1045811/1000000

end Frodo.Security.Figure5Matching.Cert640
