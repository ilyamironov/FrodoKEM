import Selector.GaussianJoint
import Selector.GaussianMomentsFrodo
import Selector.CertProof
import Selector.FigureKeyLawSlots

/-! Instantiate both integer pushforwards with exactly the smoothing
laws and active frequencies of the checked Frodo-640 certificate. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open scoped Classical GHS25.Selector.Shift.Frodo
open GHS25.Selector.Shift.Frodo (Certificate)
open Frodo.Security.Gaussian
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 10000

namespace Cert640
open private active_iff from Selector.CertProof

private theorem gauss_count (v : ℝ) (hv : v = ((2^32:ℕ):ℝ)) :
    ∃ F : Certificate χ v 2 grid, Matches χ F distFreq ∧
      (F.estimate 640).delta + 1/2^162 ≤ 1/(2:ℝ)^(138.352:ℝ) := by
  subst v
  refine ⟨certificate, ⟨?_,frodoMass_push,fun j y => shifted_push (distFreq j) y⟩,delta_margin⟩
  exact fun j hj => (active_iff j).mp hj
end Cert640

theorem gauss_certificate (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u : ℕ) (hu : u = 2^32) :
    ∃ F : Certificate (wordLaw p) (Fintype.card (Fin u)) p.b Cert640.grid,
      Matches (wordLaw p) F Cert640.distFreq ∧
      (F.estimate p.n).delta + 1/2^162 ≤ 1/(2:ℝ)^(138.352:ℝ) := by
  have eq : (Fintype.card (Fin u) : ℝ) = ((2^32 : ℕ):ℝ) := by rw [Fintype.card_fin, hu]
  obtain ⟨l,v,g⟩ := p
  change l = _ at level
  change v = _ at variant
  subst l v
  cases g <;> exact Cert640.gauss_count _ eq
end
end Frodo.Security.Figure5Matching
