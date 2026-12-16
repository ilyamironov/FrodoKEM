import Selector.ColumnJoint
import Selector.ColumnPMF
import Selector.ColumnGenerator
import Selector.FigureSelection

/-! Instantiate the single public-seed decision test for the actual
public simulation and transfer the result to shared expansion. -/
namespace Frodo.Security.Figure5Matching
open Frodo.Algebraic Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open GHS25.Selector.Shift.Frodo (seededContrast seededContrast_bounds selected_one_column)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {p : Profile} {u cap q b grid : ℕ} [NeZero u]
  {A : Setup p → Attacker p u} {tape : Finset Bits}

/-- Randomized Boolean test on a public seed, its matrix and one column. -/
def columnTester (base : Primitives) (Q : SeedMap → PublicRule p u) (F : FrequencyData p u grid) :
    Bytes 16 × Mat p.d p.n p.n → PKE.Vec p.d p.n → PMF Bool :=
  columnCoin (seededContrast Q (fun h => design p (matrixFamily p base h)) F)
    (seededContrast_bounds Q _ F)

/-- Absolute acceptance gap. Both secret and error use the IETF word law. -/
def columnAdvantage (base : Primitives) (Q : SeedMap → PublicRule p u)
    (F : FrequencyData p u grid) : ℝ :=
  Figure5FreshMatrix.colAdv (wordPMF p) (PMF.uniformOfFintype (Bytes 16))
    (Frodo.AlgebraicIetf.ops p base).gen (columnTester base Q F)

theorem columnAdvantage_nn (base : Primitives) (Q : SeedMap → PublicRule p u)
    (F : FrequencyData p u grid) : 0 ≤ columnAdvantage base Q F := abs_nonneg _

theorem weighted_column (base : Primitives) (hq : 0 < q)
    (cost : Counted p u q b A) (fit : Fin u ↪ Seed p) (F : FrequencyData p u grid) :
    let family := matrixFamily p base
    let Q := makeRule p u cap q b family A tape cost fit
    Figure5MixtureSecurity.mean (setupLaw p) (fun x =>
      weighted (pke p (model p family x)) (wire p) u cap (A x) tape) ≤
      (q:ℝ) * selectionBound p u cap q b (columnAdvantage base Q F) (F.estimate p.n).delta := by
  intro family Q
  let M := fun h => design p (matrixFamily p base h)
  let gen : Bytes 16 → Mat p.d p.n p.n := (Frodo.AlgebraicIetf.ops p base).gen
  refine weighted_of_fresh hq cost fit
    ((1 + 2*(u:ℝ)*columnAdvantage base Q F)*(F.estimate p.n).delta) ?_
  have ans := selected_one_column (χ:=wordLaw p) (u:=u) (B:=p.b) (L:=grid)
    (n:=p.n) (D:=p.d) (Z:=Bytes 16) (S:=Bytes 16) (V:=Buffers p)
    Q M F gen (matrixFamily_design p base) (readKey p) (bufferRate p) (read_law p) (rate_bound p)
  rw [seedColumnGap_eq_colAdv p gen _ (seededContrast_bounds Q M F)] at ans
  have num : (u:ℝ) = Fintype.card (Fin u) := by simp
  rw [num]
  exact ans

end
end Frodo.Security.Figure5Matching
