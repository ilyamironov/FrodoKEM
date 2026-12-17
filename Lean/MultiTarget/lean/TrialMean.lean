import WireMean

/-! Public trial tapes. The output of the selector can depend jointly on
the prekey table, the final hash, the dummy keys, messages and salts. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local instance 2000] Classical.typeDecidableEq
variable (p : Profile) (u c : ℕ) [LinearOrder (Derive p)]
abbrev Trial (p : Profile) (u c : ℕ) (X : Type) :=
  (Derive p → Field p) → F p → (GHS5.Slot u c → Field p) →
    (GHS5.Slot u c → Field p) → (GHS5.Slot u c → Salt p) → X

def avgTrial (h : Trial p u c ℝ) : ℝ :=
  mean (flat (Derive p → Field p)) fun k => mean (flat (F p)) fun f =>
    mean (flat (GHS5.Slot u c → Field p)) fun v =>
      mean (flat (GHS5.Slot u c → Field p)) fun m =>
        mean (flat (GHS5.Slot u c → Salt p)) (h k f v m)

theorem avgTrial_const (x : ℝ) : avgTrial p u c (fun _ _ _ _ _ => x) = x := by
  simp only [avgTrial,const_mean]

theorem avgTrial_mono (h g : Trial p u c ℝ)
    (le : ∀ k f v m s, h k f v m s ≤ g k f v m s) :
    avgTrial p u c h ≤ avgTrial p u c g := by
  unfold avgTrial
  exact mean_mono _ fun k _ => mean_mono _ fun f _ => mean_mono _ fun v _ =>
    mean_mono _ fun m _ => mean_mono _ fun s _ => le k f v m s

theorem avgTrial_nonneg (h : Trial p u c ℝ) (nn : ∀ k f v m s, 0 ≤ h k f v m s) :
    0 ≤ avgTrial p u c h :=
  le_trans (avgTrial_const p u c 0).ge (avgTrial_mono p u c _ _ nn)

theorem avgTrial_sum {I : Type} [Fintype I] (h : Trial p u c (I → ℝ)) :
    avgTrial p u c (fun k f v m s => ∑ i, h k f v m s i) =
      ∑ i, avgTrial p u c (fun k f v m s => h k f v m s i) := by
  simp only [avgTrial,mean_sum]

theorem avgTrial_mul (h : Trial p u c ℝ) (x : ℝ) :
    avgTrial p u c (fun k f v m s => h k f v m s * x) = avgTrial p u c h * x := by
  simp only [avgTrial,mul_comm _ x,mean_scale]

end
end Frodo.Security.SeedOnly.Wire
