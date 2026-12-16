import Selector.StatMoment
import Selector.FigureSelection

/-! The second moment gives a purely statistical price for public
selection. Both matrix generators have the same IETF coefficient law. -/
namespace Frodo.Security.Figure5Matching
open GHS25.Selector GHS25.Selector.Shift
open GHS25.Selector.Shift.Frodo (Certificate)
open Frodo.KEM (Profile)
open scoped GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 10000

namespace Cert640

theorem statCheck : statOK (fun d => row d 1) statNorm = true := by decide +kernel

theorem stat_delta : (statCertificate.estimate 640).delta ≤ (99:ℝ)/100/2^113 := by
  refine le_trans (le_of_eq ?_) (statAggregate (fun d => row d 1) statNorm
    (summand (2^16) statNorm) (small _ _ (by positivity)) (large _ _) statCheck)
  rw [Estimate.delta, Frequency.bound]
  apply congrArg ((64:ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [summand]
  rw [← mul_assoc (tilt ^ (-(4096:ℤ)) * (tilt+1) / ((grid:ℝ)*(tilt-1)))]
  rfl

private theorem stat_count (v : ℝ) (hv : v = ((2^32 : ℕ):ℝ)) :
    ∃ F : Certificate χ v 2 grid, (∀ j, conv χ.mass (F.shifts j).mass = χ.mass) ∧
      (F.estimate 640).delta ≤ (99:ℝ)/100/2^113 := by
  subst v
  exact ⟨statCertificate, statUnshifted, stat_delta⟩

end Cert640

theorem statistical640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u : ℕ) (hu : u = 2^32) :
    ∃ F : FrequencyData p u Cert640.grid,
      (∀ j, conv (wordLaw p).mass (F.shifts j).mass = (wordLaw p).mass) ∧
      (F.estimate p.n).delta ≤ (99:ℝ)/100/2^113 := by
  have eq : (Fintype.card (Fin u) : ℝ) = ((2^32 : ℕ):ℝ) := by rw [Fintype.card_fin, hu]
  obtain ⟨l,v,g⟩ := p
  change l = _ at level
  change v = _ at variant
  subst l v
  cases g <;> exact Cert640.stat_count _ eq

end
end Frodo.Security.Figure5Matching
