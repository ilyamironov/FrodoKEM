import Selector.ClassicalModel
import Selector.ClassicalTable

/-!
# The public path on a shared ideal table

Use the output law for each vector of key tapes, including tapes read from
repeated labels in the table. Averaging the empirical failure on that same
table gives the selected error in the classical CCA reduction.
-/

open Frodo.Algebraic
open GHS25.Selector
open GHS25.Selector.Shift.Frodo (encBlock decBlock)
open scoped Classical

namespace Frodo.Security.GHSFrodo.ClassicalTable
open UCCAAverage (expect)
open DeferredSampling (mean mean_comm)
open GHS.Extract (pub)
open private selected_average from Selector.ClassicalTable
open private GHS25.Selector.SeedPrefix.mean_congr from Selector.Actual
open private GHS25.Selector.SeedPrefix.unif_E GHS25.Selector.SeedPrefix.iid_E
  GHS25.Selector.SeedPrefix.split_mean GHS25.Selector.SeedPrefix.avg_E
  from Selector.Actual
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {Ω I R W : Type} [Fintype Ω] [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    [Fintype W] [Nonempty W]
    {d n u bits qXOF L : ℕ} {B δ₁ : ℝ}

/-- The same public path implements the selector both for independently
drawn key tapes and for tapes drawn from the shared key table. -/
def Matches (model : ClassicalAccess.Model Ω (Fin u) I R (Cell W n) qXOF L B δ₁)
    (sample : W → Residue d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ) : Prop :=
  ∀ (T : Table W I R n) (v : Fin u → Cell W n) (i : Fin u),
    Seed.E model.μ (fun w => model.choose w v (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
      fromTapes sample f T v i

omit [Nonempty R] in
private theorem path_labels_mean {U V : Type} [Fintype U] [Fintype V] [Nonempty V]
    (M : ClassicalAccess.Model Ω U I R V qXOF L B δ₁) :
    mean (fun T : I ⊕ R → V => mean (fun k : U → I => Seed.E M.μ (fun w =>
      Seed.select (M.choose w (fun i => T (.inl (k i))) (fun x => T (.inl x)) (fun r => T (.inr r)))
        (fun i => Seed.empirical fun r => M.failure (T (.inl (k i))) (T (.inr r)))))) =
    ClassicalAccess.actualRate M := by
  rw [mean_comm]
  simp only [ClassicalAccess.actualRate, Seed.labels, GHS25.Selector.SeedPrefix.iid_E, GHS25.Selector.SeedPrefix.unif_E]
  apply congrArg mean
  funext k
  rw [GHS25.Selector.SeedPrefix.split_mean]
  apply congrArg mean
  funext T
  exact GHS25.Selector.SeedPrefix.avg_E M.μ (fun w D => Seed.select (M.choose w (T ∘ k) T D)
    (fun i => Seed.empirical (fun r => M.failure (T (k i)) (D r))))

/-- The empirical rate of the path is the selected error of the actual
short-seed scheme, averaged over one tagged table. -/
theorem path_rate_eq (model : ClassicalAccess.Model Ω (Fin u) I R (Cell W n) qXOF L B δ₁)
    (sample : W → Residue d) (hbd : bits ≤ d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (hf : model.failure = Shift.Frodo.failure sample bits)
    (reported : Matches model sample f) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    mean (fun T => expect (STEventTrace.keys (P T).keygen u)
      (fun ks => ∑ i, f T (pub ks) i * GHS5.singleWorst (P T) (ks i))) =
      ClassicalAccess.actualRate model := by
  intro P
  refine Eq.trans ?_ (path_labels_mean model)
  refine GHS25.Selector.SeedPrefix.mean_congr ?_
  intro T
  refine Eq.trans (selected_average sample hbd f hf model.μ T
    (fun k w => model.choose w (fun i => T (.inl (k i)))
      (fun a => T (.inl a)) (fun y => T (.inr y)))
    (fun k => reported T (fun i => T (.inl (k i))))) ?_
  exact GHS25.Selector.SeedPrefix.mean_congr (fun k => rfl)

end
end Frodo.Security.GHSFrodo.ClassicalTable
