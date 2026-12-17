import WireInit

namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix
open Figure5MeasuredCCA (mean_switch)
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]
variable (pr : Ietf.Primitives) (cfg : Config p u c)
open QuantumDecapInstrument

private theorem direct_range {Z : Type} [Fintype Z] (b : Bool) (h : G₂ p)
    (P : Figure5MeasuredMulti.Program p Z u) (hist : History p u c) (ψ : State Z) :
    Figure5MeasuredMulti.direct pr cfg b h P hist ψ ∈ Set.Icc (0:ℝ) (‖ψ‖^2) := by
  induction P generalizing hist ψ with
  | done E =>
    refine ⟨QROM.acceptMass_nonneg ..,?_⟩
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Z => ℂ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ => sq_nonneg _)
  | abort => exact ⟨le_rfl,sq_nonneg _⟩
  | gate U t ih => simpa only [Figure5MeasuredMulti.direct,LinearIsometryEquiv.norm_map] using ih hist (U ψ)
  | g1 P t ih => simpa only [Figure5MeasuredMulti.direct,LinearIsometryEquiv.norm_map] using ih hist (Sequence.fixedQuery P cfg.g ψ)
  | g2 P t ih => simpa only [Figure5MeasuredMulti.direct,LinearIsometryEquiv.norm_map] using ih hist (Sequence.fixedQuery P h ψ)
  | finalHash P t ih => simpa only [Figure5MeasuredMulti.direct,LinearIsometryEquiv.norm_map] using ih hist (Sequence.fixedQuery P cfg.f ψ)
  | observe L t ih =>
    have total : (∑ o, ‖MeasNoRecord.project L ψ o‖^2)=‖ψ‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by simp [MeasNoRecord.project,apply_ite]
    exact ⟨Finset.sum_nonneg (fun o _ => (ih o hist _).1),
      (Finset.sum_le_sum (fun o _ => (ih o hist (MeasNoRecord.project L ψ o)).2)).trans_eq total⟩
  | decap i ct t ih =>
    rw [Figure5MeasuredMulti.direct]
    split <;> exact ih _ hist ψ
  | challenge i t ih =>
    rw [Figure5MeasuredMulti.direct]
    split
    · exact ih _ _ ψ
    · exact ⟨le_rfl,sq_nonneg _⟩

private theorem avg_range {I : Type} [Fintype I] (μ : PMF I) (f : I → ℝ)
    (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : mean μ f ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [←const_mean μ 0]
    exact mean_mono μ (fun i _ => (h i).1)
  · rw [←const_mean μ 1]
    exact mean_mono μ (fun i _ => (h i).2)

theorem actualMean_prob (b : Bool) (t : Parallel.Program p W n u) (ψ : State (Parallel.Work p W n))
    (unit : ‖ψ‖ = 1) : actualMean pr cfg b t ψ ∈ Set.Icc (0:ℝ) 1 := by
  have point (tape : Tape p u c) (f : F p) (h : G₂ p) :
      Parallel.batched pr {cfg with tape,f} b h t Hist.empty ψ ∈ Set.Icc (0:ℝ) 1 := by
    rw [←Parallel.compile_direct]
    simpa only [unit,one_pow] using
      direct_range pr {cfg with tape,f} b h (Parallel.compile t) Hist.empty ψ
  let : ∀ A : Type, DecidableEq A := Classical.typeDecidableEq
  unfold actualMean
  apply avg_range
  intro tape
  apply avg_range
  intro f
  apply avg_range
  exact point tape f

end
end Frodo.Security.SeedOnly.Wire
