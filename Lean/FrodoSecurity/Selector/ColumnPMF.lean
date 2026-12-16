import Selector.FigureKeyLawSlots
import SecurityProofs.Classical.Figure5.FreshMatrixHybrid

/-! The seeded-column test is a randomized Boolean decision rule. Its
acceptance probability agrees exactly with the real-valued test kernel.
The external sample has the unshifted Frodo coefficient distribution. -/
namespace Frodo.Security.Figure5Matching
open Frodo.Algebraic
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo (seedColumnGap)
open scoped GHS25.Selector.Shift.Frodo
noncomputable section

variable {Z : Type} {d n : ℕ}

/-- The matrix is determined by the published seed in both games. -/
def columnCoin (T : Z → PKE.Vec d n → ℝ) (bounded : ∀ z y, 0 ≤ T z y ∧ T z y ≤ 1)
    (a : Z × Mat d n n) (y : PKE.Vec d n) : PMF Bool :=
  PMF.bernoulliENNReal (ENNReal.ofReal (T a.1 y)) (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (bounded a.1 y).2)

theorem columnCoin_win (T : Z → PKE.Vec d n → ℝ)
    (bounded : ∀ z y, 0 ≤ T z y ∧ T z y ≤ 1) (a : Z × Mat d n n) (y : PKE.Vec d n) :
    Hybrid.win (columnCoin T bounded a y) = T a.1 y := by
  exact ENNReal.toReal_ofReal (bounded a.1 y).1

private theorem win_bind {Y : Type} [Fintype Y] (p : PMF Y) (f : Y → PMF Bool) :
    Hybrid.win (p.bind f) = ∑ x, (p x).toReal * Hybrid.win (f x) := by
  rw [Hybrid.win, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul, Hybrid.win]
  · intro x _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem win_uniform {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → PMF Bool) :
    Hybrid.win ((PMF.uniformOfFintype Y).bind f) =
      (Law.uniform Y).avg (fun x => Hybrid.win (f x)) := by
  simp [win_bind, Law.avg, Law.uniform, PMF.uniformOfFintype_apply]

private theorem win_noise (χ : PMF (Residue d)) (μ : Law (Residue d))
    (eq : ∀ x, (χ x).toReal = μ.mass x) (f : PKE.Vec d n → PMF Bool) :
    Hybrid.win ((PKE.noiseVec χ n).bind f) =
      (μ.iid (Fin n)).avg (fun x => Hybrid.win (f x)) := by
  simp only [win_bind, Law.avg, Law.iid, PKE.noiseVec, Hybrid.inds_apply,
    ENNReal.toReal_prod, eq]

variable [Fintype Z] [Nonempty Z]

/-- Forgetting the explicit coin and keeping its mean preserves the
absolute acceptance gap for an arbitrary coefficient distribution. -/
theorem kernel_gap_eq_colAdv (gen : Z → Mat d n n) (χ : PMF (Residue d)) (μ : Law (Residue d))
    (eq : ∀ x, (χ x).toReal = μ.mass x) (T : Z → PKE.Vec d n → ℝ)
    (bounded : ∀ z y, 0 ≤ T z y ∧ T z y ≤ 1) :
    seedColumnGap gen μ T =
      Figure5FreshMatrix.colAdv χ (PMF.uniformOfFintype Z) gen (columnCoin T bounded) := by
  simp only [seedColumnGap, Figure5FreshMatrix.colAdv, Figure5FreshMatrix.keyDesign,
    Hybrid.single, PKE.lweCol, PKE.flatCol,
    PMF.bind_map, Function.comp_apply, PMF.bind_bind, win_uniform, win_noise χ μ eq,
    columnCoin_win]

/-- One signed sample reduced modulo the profile modulus. -/
def wordPMF (p : Profile) : PMF (Residue p.d) :=
  Figure5FreshMatrix.residueLaw p.d (AdaptiveNoise.signedLaw p)

theorem wordPMF_ietf (p : Profile) :
    wordPMF p = Figure5FreshMatrix.residueLaw p.d
      (SamplerLaw.uniformWord.map (Frodo.Ietf.Sample p)) := by
  rw [SamplerLaw.sample_law]
  rfl

/-- One ordinary seeded-column game, with the same unshifted secret
and error law as in the Figure 5 fresh-matrix reduction. -/
theorem seedColumnGap_eq_colAdv (p : Profile) (gen : Z → Mat p.d p.n p.n)
    (T : Z → PKE.Vec p.d p.n → ℝ) (bounded : ∀ z y, 0 ≤ T z y ∧ T z y ≤ 1) :
    seedColumnGap gen (wordLaw p) T =
      Figure5FreshMatrix.colAdv (wordPMF p) (PMF.uniformOfFintype Z) gen (columnCoin T bounded) :=
  kernel_gap_eq_colAdv gen (wordPMF p) (wordLaw p) (fun _ => rfl) T bounded

end
end Frodo.Security.Figure5Matching
