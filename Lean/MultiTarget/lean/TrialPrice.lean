import TrialMean
import Selector.ForkGame

/-! Average over the selector's internal randomness. The probability of
choosing a user may depend on every salt. Joint concavity keeps the mean
occupancy and the mean selected failure in separate arguments. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA GHS5
open Figure5MixtureSecurity SHAKEMatrix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 255000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

private theorem price_mix {I : Type} [Fintype I] (μ : PMF I) (Q d : ℕ)
    (ε T : ℝ) (lo : 0 ≤ ε) (ht : 0 ≤ T) (r a : I → ℝ)
    (nn : ∀ i, 0 ≤ r i)
    (h : ∀ i, a i ≤ failurePrice Q d (r i) ε T + jointPrice ε Q d T) :
    mean μ a ≤ failurePrice Q d (mean μ r) ε T + jointPrice ε Q d T := by
  apply (mean_mono μ (fun i _ => h i)).trans
  rw [mean_add, const_mean]
  exact add_le_add (selection_price_mean μ Q d ε lo r (fun _ => T)
    nn (fun _ => ht) le_rfl (const_mean μ T).le) le_rfl

private def slotFintype (u c : ℕ) (S : Type) [Fintype S] : Fintype (Slot u c → S) := inferInstance

private theorem price_salt {u c : ℕ} {S : Type} [Fintype S] [Nonempty S]
    (enum : Fintype (Slot u c → S)) (Q d : ℕ) (ε : ℝ) (lo : 0 ≤ ε)
    (h : (Slot u c → S) → ℝ) (nn : ∀ s, 0 ≤ h s) :
    (@mean _ enum (@flat _ enum _) fun s =>
      failurePrice Q d (h s) ε (peak s) + jointPrice ε Q d (peak s)) ≤
      failurePrice Q d (@mean _ enum (@flat _ enum _) h) ε (tau u c S) +
      jointPrice ε Q d (tau u c S) := by
  rw [Subsingleton.elim enum (slotFintype u c S)]
  clear enum
  unfold slotFintype
  rw [mean_add]
  exact add_le_add (selection_price_mean (flat (Slot u c → S)) Q d ε lo h (fun s => peak s) nn
    (fun _ => by positivity) le_rfl (mean_peak (u:=u) (c:=c) (S:=S)))
    (average_jointPrice (u:=u) (c:=c) (S:=S) ε Q d)

attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local instance 2000] Classical.typeDecidableEq

theorem avgTrial_price (p : Profile) (u c Q d : ℕ) [LinearOrder (Derive p)]
    (ε : ℝ) (lo : 0 ≤ ε) (h : Trial p u c ℝ) (nn : ∀ k f v m s, 0 ≤ h k f v m s) :
    avgTrial p u c (fun k f v m s =>
      failurePrice Q d (h k f v m s) ε (peak s) + jointPrice ε Q d (peak s)) ≤
      failurePrice Q d (avgTrial p u c h) ε (tau u c (Salt p)) +
      jointPrice ε Q d (tau u c (Salt p)) := by
  have ht : 0 ≤ tau u c (Salt p) := by unfold tau; positivity
  unfold avgTrial
  refine price_mix _ Q d ε _ lo ht _ _ ?_ ?_
  · exact fun k => selection_mean_nn _ fun f => selection_mean_nn _ fun v =>
      selection_mean_nn _ fun m => selection_mean_nn _ (nn k f v m)
  intro k
  refine price_mix _ Q d ε _ lo ht _ _ ?_ ?_
  · exact fun f => selection_mean_nn _ fun v => selection_mean_nn _ fun m =>
      selection_mean_nn _ (nn k f v m)
  intro f
  refine price_mix _ Q d ε _ lo ht _ _ ?_ ?_
  · exact fun v => selection_mean_nn _ fun m => selection_mean_nn _ (nn k f v m)
  intro v
  refine price_mix _ Q d ε _ lo ht _ _ ?_ ?_
  · exact fun m => selection_mean_nn _ (nn k f v m)
  intro m
  exact price_salt _ Q d ε lo (h k f v m) (nn k f v m)

end
end Frodo.Security.SeedOnly.Wire
