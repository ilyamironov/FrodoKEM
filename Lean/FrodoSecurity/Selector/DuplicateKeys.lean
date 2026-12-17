import Selector.DuplicateAtom
import SecurityProofs.Figure5.ResidualIdeal

/-!
Probability of duplicate serialized public keys with a *shared* ideal
key-noise table. Average over the common table after exposing both pairs
of independent local labels. The public matrix generator is arbitrary.
-/
namespace Frodo.Security.Figure5Matching
open Frodo Ietf Figure5Profile Figure5Expansion Figure5KeyAtom
open Figure5MixtureSecurity (mean mean_mono mean_scale const_mean)
open UCCAAverage (expect)
open Frodo.KEM (Profile)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local instance] bytesSampler keyFintype secretFintype

open private pair_bound bind_expect ret_expect draw_expect
  from SecurityProofs.Figure5.ResidualDuplicate
open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private Figure5Expansion.indicator_mean from SecurityProofs.Figure5.IdealExpansionCCA

private theorem response_marginal (p : Profile) (base : Primitives) (T : Table p)
    (f : Figure5ExpansionAtom.Mat p → ℝ) :
    expect (pke p (primitives p base T)).keygen (fun x => f (view p x.1)) =
      DeferredSampling.mean (fun r => DeferredSampling.mean (fun z => f (blockAtKey p base T r z))) := by
  let o := AlgebraicIetf.ops p (primitives p base T)
  change expect (coins p >>= fun x => pure (Algebraic.pkeKeygen o (o.matrixSeed x.2) x.1))
    (fun x => f (view p x.1)) = _
  rw [bind_expect]
  simp only [coins, bind_expect, ret_expect, draw_expect, o, view_actual]

/-- Collision of the transposed response fields on two draws of local key coins. -/
def keyPairCost (p : Profile) (base : Primitives) (T : Table p) : ℝ :=
  DeferredSampling.mean fun r => DeferredSampling.mean fun z =>
    DeferredSampling.mean fun t => DeferredSampling.mean fun y =>
      if blockAtKey p base T r z = blockAtKey p base T t y then 1 else 0

private theorem duplicate_by_pairs (p : Profile) (base : Primitives) (T : Table p) (u : ℕ) :
    duplicate (pke p (primitives p base T)) (wire p) u ≤
      (u.choose 2 : ℝ) * keyPairCost p base T := by
  have same (x y : Pub p) (h : (wire p).pk x = (wire p).pk y) :
      view p x = view p y := congrArg (view p) (Figure5Wire.pk_field_inj p h)
  have eq (f : Fin u → Bits) :
      collision f = if Function.Injective f then (0 : ℝ) else 1 := by
    unfold collision
    by_cases h : Function.Injective f <;> simp only [h,ite_true,ite_false]
  simp only [duplicate,eq]
  apply (pair_bound (pke p (primitives p base T)).keygen (Figure5Profile.key_total p _) u
    (wire p).pk (view p) same).trans_eq
  apply congrArg (fun a : ℝ => (u.choose 2 : ℝ) * a)
  have outer := response_marginal p base T (fun b => DeferredSampling.mean fun t =>
    DeferredSampling.mean fun y => if b = blockAtKey p base T t y then 1 else 0)
  refine Eq.trans ?_ outer
  apply congrArg (expect (pke p (primitives p base T)).keygen)
  funext pair
  exact response_marginal p base T (fun b => if view p pair.1 = b then 1 else 0)

private theorem average_swap {X Y : Type} [Fintype X] [Fintype Y] (μ : PMF X) (f : X → Y → ℝ) :
    mean μ (fun x => DeferredSampling.mean (f x)) =
    DeferredSampling.mean (fun y => mean μ (fun x => f x y)) := by
  simp only [mean,DeferredSampling.mean,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem one_pair (p : Profile) (base : Primitives) (r t : Seed p) (z y : Bytes 16) :
    mean (tableLaw p) (fun T => if blockAtKey p base T r z = blockAtKey p base T t y then 1 else 0)
      ≤ (if r = t then (1:ℝ) else 0) + 1 / 2^Spreadness.gamma (SamplerLaw.level p) := by
  by_cases h : r = t
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply le_trans _ (const_mean (tableLaw p) 1).le
    apply mean_mono
    intro T _
    split <;> norm_num
  rw [ite_eq_right h,zero_add]
  let B := fun T => blockAtKey p base T r z = blockAtKey p base T t y
  have eq := Figure5Expansion.indicator_mean (tableLaw p) B
  have same (T : Table p) :
      (if blockAtKey p base T r z = blockAtKey p base T t y then (1:ℝ) else 0) =
      (@ite ℝ (B T) (Classical.propDecidable (B T)) 1 0) := by
    by_cases hT : blockAtKey p base T r z = blockAtKey p base T t y <;> simp [B,hT]
  refine le_trans (le_of_eq (Eq.trans (congrArg (mean (tableLaw p)) (funext same)) eq)) ?_
  apply (ENNReal.toReal_mono (by finiteness) (distinct_key_collision p base r t h z y)).trans_eq
  simp [one_div]

/-- Averaging over the actual tagged table bounds the two-user response collision. -/
theorem mean_key_pair (p : Profile) (base : Primitives) :
    mean (tableLaw p) (keyPairCost p base) ≤
      seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p) := by
  unfold keyPairCost
  simp only [average_swap]
  have bound {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (b : ℝ) (h : ∀ x, f x ≤ b) :
      DeferredSampling.mean f ≤ b :=
    (DeferredSampling.mean_le _ _ h).trans_eq (DeferredSampling.mean_const b)
  apply bound; intro r
  apply bound; intro z
  have cost : DeferredSampling.mean (fun t : Seed p => if r = t then (1:ℝ) else 0) = seedMass p := by
    simp [DeferredSampling.mean,seedMass,Figure5ExpansionAtom.byte_card,Seed]
  rw [← cost,← DeferredSampling.mean_add_const]
  apply DeferredSampling.mean_le; intro t
  apply bound; intro y
  exact one_pair p base r t z y

/-- Fixed matrix generator, averaged over only the tagged expansion table. -/
theorem mean_table_duplicate_tight (p : Profile) (base : Primitives) (u : ℕ) :
    mean (tableLaw p) (fun T => duplicate (pke p (primitives p base T)) (wire p) u) ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) := by
  apply (mean_mono (tableLaw p) (fun T _ => duplicate_by_pairs p base T u)).trans
  rw [mean_scale]
  exact mul_le_mul_of_nonneg_left (mean_key_pair p base) (by positivity)

/-- A pair may share a key-noise seed. With distinct labels, matching
the public response requires matching every entry of the error matrix.
The bound holds even with a constant matrix-seed function. -/
theorem mean_duplicate_tight (p : Profile) (family : SeedMap → Primitives) (u : ℕ) :
    mean (setupLaw p) (fun x => duplicate (pke p (model p family x)) (wire p) u) ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) := by
  rw [setup_mean]
  apply le_trans _ (DeferredSampling.mean_const (X := SeedMap) _).le
  apply DeferredSampling.mean_le
  intro g
  exact mean_table_duplicate_tight p (family g) u

end
end Frodo.Security.Figure5Matching
