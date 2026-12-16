import Selector.ClassicalReference
import Selector.ClassicalMix
import Selector.FigureScores

/-! Transfer a public selector with counted table access. The public key
can be any deterministic function of the user's master seed and key tape.
This permits seeded matrices without changing the table correction. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open GHS25.Selector GHS25.Selector.ClassicalAccess
open GHSFrodo.ClassicalTable (Procedure)
open private GHSFrodo.ClassicalTable.reference_split from Selector.ClassicalReference
open private GHSFrodo.ClassicalTable.path_labels_mean from Selector.ClassicalReal
open private GHS25.Selector.SeedPrefix.unif_E from Selector.Actual
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {I R V Z PK Ω : Type} [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    [Fintype V] [Nonempty V] [Fintype Z] [Nonempty Z] [Fintype Ω]
    {u b e : ℕ} {B δ : ℝ}

section
variable (proc : Procedure Ω I R V PK (Fin u) b e)
    (key : Z → V → PK) (noise : Noise (Fin u) V B δ) (fit : Fin u ↪ I)

private def seededModel :
    Model ((Fin u → Z) × Ω) (Fin u) I R V b (min (Fintype.card R) (b+e)) B δ where
  toNoise := noise
  μ := Seed.joint (Shift.Law.uniform (Fin u → Z)) proc.μ
  fit := fit
  choose w v := (proc.path w.2 (fun j => key (w.1 j) (v j))).choose
  valid w v := (proc.path w.2 (fun j => key (w.1 j) (v j))).valid
  reads w v := (proc.path w.2 (fun j => key (w.1 j) (v j))).reads

omit [Nonempty R] in
private theorem empirical_eq :
    tableScore key noise.failure proc.output = actualRate (seededModel proc key noise fit) := by
  rw [← GHSFrodo.ClassicalTable.path_labels_mean]
  unfold tableScore
  refine equal_means _ _ ?_
  intro T
  refine equal_means _ _ ?_
  intro k
  simp only [seededModel,Seed.joint_avg,GHS25.Selector.SeedPrefix.unif_E]
  refine equal_means _ _ ?_
  intro z
  simp only [Seed.select,Seed.E_sum,Seed.E_mul,Procedure.output]
  rfl

omit [Nonempty I] [Nonempty R] in
private theorem independent_eq :
    referenceRate (seededModel proc key noise fit) = freshScore key noise.p proc.output := by
  rw [GHSFrodo.ClassicalTable.reference_split, freshScore, mean_comm (X:=Fin u → Z)]
  refine equal_means _ _ ?_
  intro v
  simp only [seededModel,Seed.joint_avg,GHS25.Selector.SeedPrefix.unif_E]
  rw [mean_comm]
  refine equal_means _ _ ?_
  intro z
  simp only [Seed.select,Seed.E_sum,Seed.E_mul,averagedVisits,Procedure.output]
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.sum_mul, div_mul_eq_mul_div]

omit [Nonempty I] [Nonempty R] in
private theorem valid_avg (pk : Fin u → PK) :
    Seed.IsSelection (averagedVisits proc.output pk) := by
  constructor
  · intro i
    unfold averagedVisits Procedure.output
    rw [← GHS25.Selector.SeedPrefix.unif_E]
    exact Seed.E_nonneg _ fun T => Seed.E_nonneg _ fun w => ((proc.path w pk).valid _ _).nonneg i
  · unfold averagedVisits Procedure.output
    simp only [← GHS25.Selector.SeedPrefix.unif_E, ← Seed.E_sum]
    apply le_trans _ (Seed.E_const (Shift.Law.uniform (I ⊕ R → V)) 1).le
    apply Seed.E_mono
    intro T
    apply le_trans _ (Seed.E_const proc.μ 1).le
    exact Seed.E_mono _ fun w => ((proc.path w pk).valid _ _).total

end

/-- The same public algorithm supplies the real and independent weights. -/
theorem transfer_visits [Fintype PK] (key : Z → V → PK)
    (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ)
    (noise : Noise (Fin u) V B δ) (fit : Fin u ↪ I)
    (budget : ∀ pk, Mix b e (fun T => f T pk)) :
    (∀ pk, Seed.IsSelection (averagedVisits f pk)) ∧
    tableScore key noise.failure f ≤ freshScore key noise.p f +
      correction u (Fintype.card I) (Fintype.card R) b (min (Fintype.card R) (b+e)) B δ := by
  obtain ⟨Ω, inst, proc, same⟩ := Mix.procedure f budget
  have eq : proc.output = f := funext fun T => funext fun pk => funext (same T pk)
  rw [← eq, empirical_eq proc key noise fit, ← independent_eq proc key noise fit]
  refine ⟨valid_avg proc, ?_⟩
  simpa only [Fintype.card_fin] using transfer (seededModel proc key noise fit)

end
end Frodo.Security.Figure5Matching
