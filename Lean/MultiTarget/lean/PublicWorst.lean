import PublicTGame
import CoherentAccess
import Selector.Actual

/-! Statistical error bound with the shared expansion oracle.

The maximum over users is taken at each realised table. Repeated key
seeds are retained, even if the number of users exceeds the seed space.
This estimate places no query bound on the selector. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion Figure5MixtureSecurity
open Figure5Matching Figure5MeasuredMulti ExtractableFrodoFailure
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Statistical
open GHS25.Selector
open GHS25.Selector.Seed
open GHS25.Selector.Shift.Law (uniform)
open private GHS25.Selector.SeedPrefix.iid_uniform from Selector.SeedPrefix
open private GHS25.Selector.SeedPrefix.unif_E GHS25.Selector.SeedPrefix.iid_E
  GHS25.Selector.SeedPrefix.split_mean from Selector.Actual

variable {U R I V : Type} [Fintype U] [Nonempty U] [Fintype R] [Nonempty R]
    [Fintype V] [Nonempty V] {B δ : ℝ}

/-- One independent buffer per user. The joint root-mean-square deviation
controls all empirical errors even though users share encryption entries. -/
private theorem iid_max (k : U → I) (p : V → ℝ) (x : V → V → ℝ)
    (binary : ∀ v d, x v d = 0 ∨ x v d = 1)
    (avg : ∀ v, E (uniform V) (x v) = p v)
    (single : E (uniform V) p ≤ δ)
    (m : (U → V) → ℝ) (major : ∀ v i, p (v i) ≤ m v)
    (bound : E ((uniform V).iid U) m ≤ B) :
    E ((uniform V).iid U) (fun v => E ((uniform V).iid R) fun D =>
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => empirical fun r => x (v (representative k i)) (D r))) ≤
      B + Real.sqrt ((Fintype.card U : ℝ) * δ / Fintype.card R) := by
  let μ := joint ((uniform V).iid U) ((uniform V).iid R)
  let f := fun w : (U → V) × (R → V) => fun i r => x (w.1 i) (w.2 r)
  let rate := fun w : (U → V) × (R → V) => fun i => p (w.1 i)
  have mom (i : U) : Moments μ (fun w => rate w i) (fun w => f w i) δ := by
    apply ideal_moments ((uniform V).iid U) (uniform V) (fun v => p (v i))
      (fun v => x (v i)) (fun v => binary _) (fun v => avg _)
    rw [iid_row]
    exact single
  have mx : E μ (fun w => m w.1) ≤ B := by
    simpa only [μ, joint_avg, E_const] using bound
  have goal := add_le_add mx (expected_radius (p:=rate) (x:=f) mom)
  rw [← E_add] at goal
  let cost := fun w : (U → V) × (R → V) => Finset.univ.sup' Finset.univ_nonempty
    (fun i => empirical (f w (representative k i)))
  refine (joint_avg ((uniform V).iid U) ((uniform V).iid R) cost).symm.trans_le ?_
  apply le_trans _ goal
  apply E_mono
  intro w
  apply Finset.sup'_le
  intro i _
  let j := representative k i
  have dev := (le_abs_self _).trans
    (radius_bound (fun l => empirical (f w l) - rate w l) j)
  exact (sub_le_iff_le_add'.mp dev).trans (add_le_add (major w.1 j) le_rfl)

variable [Fintype I]

/-- For fixed key labels, use one of those buffers per occupied address.
Duplicate indices can only reduce the maximum. -/
theorem table_max (k : U → I) (p : V → ℝ) (x : V → V → ℝ)
    (binary : ∀ v d, x v d = 0 ∨ x v d = 1)
    (avg : ∀ v, E (uniform V) (x v) = p v)
    (single : E (uniform V) p ≤ δ)
    (m : (U → V) → ℝ) (major : ∀ v i, p (v i) ≤ m v)
    (bound : E (uniform (U → V)) m ≤ B) :
    DeferredSampling.mean (fun T : I ⊕ R → V => Finset.univ.sup' Finset.univ_nonempty
      (fun i => DeferredSampling.mean fun r => x (T (.inl (k i))) (T (.inr r)))) ≤
      B + Real.sqrt ((Fintype.card U : ℝ) * δ / Fintype.card R) := by
  let test := fun v : U → V => E ((uniform V).iid R) fun D =>
    Finset.univ.sup' Finset.univ_nonempty
      (fun i => empirical fun r => x (v i) (D r))
  have h := planted_mean k (fun (_ : I → V) v => test v)
  rw [E_const, ← GHS25.Selector.SeedPrefix.iid_uniform U V] at h
  rw [← GHS25.Selector.SeedPrefix.iid_uniform U V] at bound
  have result := h.symm.trans_le (iid_max (R:=R) k p x binary avg single m major bound)
  rw [GHS25.Selector.SeedPrefix.split_mean]
  simp only [test, GHS25.Selector.SeedPrefix.unif_E, GHS25.Selector.SeedPrefix.iid_E] at result
  exact result

end Statistical

open private rate_eq from SelTransferLaw

/-- The generic table and byte-level table can use different decision
procedures for address equality. Their finite uniform means coincide. -/
private theorem reindex_mean {X : Type} [ι : Fintype X] {κ : Fintype X} {f : X → ℝ} {B : ℝ}
    (h : @DeferredSampling.mean X κ f ≤ B) : @DeferredSampling.mean X ι f ≤ B := by
  rw [Subsingleton.elim ι κ]
  exact h

/-- The same independent-noise estimate used for the key-query charge
also bounds the statistical alternative, with only the empirical correction. -/
theorem publicWorst_of_fresh {p : Profile} {u : ℕ} [NeZero u] [Fintype (Setup p u)]
    {B : ℝ} (h : FreshMax p u B) :
    publicWorst p u ≤ B + Real.sqrt ((u:ℝ) * table4 p / Fintype.card (Seed p)) := by
  obtain ⟨m, _, major, bound⟩ := h
  unfold publicWorst
  rw [mean_law]
  refine le_trans ?_ (const_mean (SHAKEMatrix.flat (Fin u → KeyCoins p)) _).le
  apply mean_mono
  intro key _
  simp only [const_mean,unpack_mean,rate_eq]
  have result := Statistical.table_max (R:=Seed p) (fun i => (key i).1)
    (bufferRate p) (bufferBad p) (bufferNoise p u).binary (bufferNoise p u).rate
    (bufferNoise p u).single m major bound
  rw [Fintype.card_fin] at result
  exact reindex_mean (ι:=inferInstance) result

end
end Frodo.Security.SeedOnly.Wire
