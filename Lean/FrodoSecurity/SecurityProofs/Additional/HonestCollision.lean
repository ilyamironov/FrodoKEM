import SecurityProofs.Additional.RobustnessBinding
import SecurityProofs.Figure5.ResidualDuplicate

/-! # Honest public-key collisions in the Figure 5 binding games

The collision term in Section 7.3 is bounded for any fixed primitive by
the probability that two transmitted matrix seeds coincide. An explicit
numerical bound follows upon averaging over a shared ideal seed map. -/
namespace Frodo.Security.Section73.RobustnessBinding

open Frodo Frodo.Ietf OracleComp DeferredSampling UCCAAverage Figure5Profile Figure5Matching
open Frodo.KEM (Profile)
open private Figure5Matching.seed_marginal from SecurityProofs.Figure5.ResidualDuplicate
open scoped Classical ENNReal
noncomputable section

/-- Equal public keys have equal transmitted matrix seeds. This step
requires no assumption on the primitive or on the noise distribution. -/
theorem pkCollisionProb_le_seedCollision (p : Profile) (h : Primitives) :
    pkCollisionProb p h ≤ seedCollision p h := by
  let := finitePub p
  let := finiteSK p
  let g : Bytes 16 → Bytes 16 := (AlgebraicIetf.ops p h).matrixSeed
  have inner (v : Bytes 16) := Figure5Matching.seed_marginal p h (fun y => if v = y then (1:ℝ) else 0)
  have outer := Figure5Matching.seed_marginal p h (fun x => mean fun z : Bytes 16 => if x = g z then 1 else 0)
  refine le_trans ?_ outer.le
  unfold pkCollisionProb probE
  rw [probEvent_eq_eq_probOutput, bind_mass]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only [g]
  erw [bind_mass, ← inner a.1.seedA]
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases eq : a.1 = b.1
  · simp [eq]
    erw [ite_eq_left rfl]
  · simp [eq]
    split <;> norm_num

/-- A single ideal 128-bit function serves both honest key generations.
The two master inputs can coincide, or distinct inputs can map to the
same seed. Each case costs at most one in `2^128`, averaged over the table.
Other primitive operations may depend on that same table. -/
theorem ideal_pkCollisionProb_bound (p : Profile) (family : (Bytes 16 → Bytes 16) → Primitives)
    (table : ∀ g z, (AlgebraicIetf.ops p (family g)).matrixSeed z = g z) :
    mean (fun g => pkCollisionProb p (family g)) ≤ 2 / (2:ℝ)^128 :=
  (mean_le _ _ (fun g => pkCollisionProb_le_seedCollision p (family g))).trans
    (ideal_seedCollision_bound p family table)

end
end Frodo.Security.Section73.RobustnessBinding
