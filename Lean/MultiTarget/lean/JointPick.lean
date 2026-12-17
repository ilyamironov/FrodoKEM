import Owner
import SelTransferTable
import TrialHop

/-! A single public selection procedure for the two KEM branches.
It draws a private fair bit. All weighting and tape averages precede
the fresh encryption trial. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open ExtractableFrodoFailure
open Frodo.KEM (Profile)
open GHS25.Selector.Seed (IsSelection)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c Q : ℕ)
local notation "J" => GHS5.Slot u c

def pick : Weight p u :=
  fun T pk g fb i => (1/2:ℝ) *
    (selWeight base A c Q true T pk g fb i + selWeight base A c Q false T pk g fb i)

theorem pick_valid (D d : ℕ) (fit : ∀ keys, Parallel.Fits (A.play keys) D Q d) :
    ∀ T pk g fb, IsSelection (pick base A c Q T pk g fb) := by
  intro T pk g fb
  constructor
  · intro i
    exact mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (add_nonneg
      (selWeight_nonneg base A c Q true T pk g fb i)
      (selWeight_nonneg base A c Q false T pk g fb i))
  · unfold pick
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (selWeight_sum base A c Q true T pk g fb D d fit)
        (selWeight_sum base A c Q false T pk g fb D d fit))
      (by norm_num : 0 ≤ (1/2:ℝ))).trans (by norm_num)

theorem pick_enc_eq :
    ∀ T T' pk g fb i, T .enc = T' .enc →
      pick base A c Q T pk g fb i = pick base A c Q T' pk g fb i := by
  intro T T' pk g fb i henc
  unfold pick
  rw [selWeight_enc_eq base A c Q true T T' pk g fb i henc,
    selWeight_enc_eq base A c Q false T T' pk g fb i henc]

variable (θ : Setup p u)

def onBit (b : Bool) : ℝ :=
  ∑ i, selWeight base A c Q b θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
    rate p θ.2.1 (θ.1 i).1

theorem onBit_nonneg (b : Bool) : 0 ≤ onBit base A c Q θ b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (selWeight_nonneg ..) (rate_nonneg ..)

def picked : ℝ :=
  ∑ i, pick base A c Q θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
    rate p θ.2.1 (θ.1 i).1

theorem picked_eq :
    picked base A c Q θ = (1/2:ℝ) * (onBit base A c Q θ true + onBit base A c Q θ false) := by
  unfold picked pick onBit
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,add_mul]

theorem picked_nonneg : 0 ≤ picked base A c Q θ :=
  (picked_eq base A c Q θ).symm ▸ mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ))
    (add_nonneg (onBit_nonneg base A c Q θ true) (onBit_nonneg base A c Q θ false))

theorem trialRate_nn (b : Bool) (_inj : Function.Injective (digest (cfg base c θ)))
    (k : Derive p → Field p) (f : F p) (v m : J → Field p) (s : J → Salt p) :
    0 ≤ trialRate (primitives p base θ.2.1) (cfg base c θ) b (Classical.arbitrary _)
      (A.play (cfg base c θ).pubs) (A.initial (cfg base c θ).pubs) Q k f v m s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (weight_nonneg ..) ENNReal.toReal_nonneg

theorem onBit_eq_trialRate (b : Bool) (inj : Function.Injective (digest (cfg base c θ))) :
    onBit base A c Q θ b = avgTrial p u c (trialRate (primitives p base θ.2.1) (cfg base c θ) b (Classical.arbitrary _)
      (A.play (cfg base c θ).pubs) (A.initial (cfg base c θ).pubs) Q) := by
  unfold trialRate
  simp only [avgTrial_sum,avgTrial_mul,singleWorst_eq_rate p base u c θ inj]
  unfold onBit selWeight
  simp only [trialWeight_eq]

end
end Frodo.Security.SeedOnly.Wire
