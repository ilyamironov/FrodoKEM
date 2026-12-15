import Selector.ClassicalImplementation
import Selector.ClassicalTransfer

/-!
# The independent public rule for a classical table procedure

A single procedure on public keys supplies both the real experiment and
the fresh-tape rule. The latter simply runs it with an independent table.
The one-column tests use the averaged output of this same procedure.
-/

open Frodo.Algebraic
open GHS25.Selector
open GHS25.Selector.Shift.Frodo (encBlock decBlock columnGap)
open scoped Classical

namespace Frodo.Security.GHSFrodo.ClassicalTable
open DeferredSampling (mean mean_comm)
open UCCAAverage (expect)
open GHS.Extract (pub)
open private GHS25.Selector.SeedPrefix.unif_E GHS25.Selector.SeedPrefix.iid_E
  GHS25.Selector.SeedPrefix.split_mean GHS25.Selector.SeedPrefix.avg_E
  GHS25.Selector.SeedPrefix.mean_congr from Selector.Actual
open private Frodo.Security.GHSFrodo.ClassicalFresh.key_average from Selector.ClassicalFresh
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 12000
set_option linter.unusedSectionVars false

variable {Ω I R W : Type} [Fintype Ω] [Fintype I] [Fintype R]
    [Fintype W] [Nonempty W]
    {d n u bits qXOF L grid : ℕ} {B δ₁ e : ℝ}
    {χ : Shift.Law (Residue d)}

private theorem reference_split {U V : Type} [Fintype U] [Fintype V] [Nonempty V]
    (M : ClassicalAccess.Model Ω U I R V qXOF L B δ₁) :
    ClassicalAccess.referenceRate M =
      mean (fun v : U → V => mean (fun T : I ⊕ R → V => Seed.E M.μ (fun w =>
        Seed.select (M.choose w v (fun a => T (.inl a)) (fun r => T (.inr r)))
          (fun i => M.p (v i))))) := by
  simp only [ClassicalAccess.referenceRate, GHS25.Selector.SeedPrefix.iid_E,
    GHS25.Selector.SeedPrefix.unif_E]
  rw [mean_comm]
  apply congrArg mean
  funext v
  rw [GHS25.Selector.SeedPrefix.split_mean]
  apply congrArg mean
  funext T
  exact (GHS25.Selector.SeedPrefix.avg_E M.μ (fun w D =>
    Seed.select (M.choose w v T D) (fun i => M.p (v i)))).symm

/-- Averaging the public weights over an independent persistent table
gives the correct rule for the fresh LWE tests. -/
def averaged (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (pk : Fin u → PKE.Design d n) (i : Fin u) : ℝ :=
  mean (fun T => f T pk i)

theorem reference_eq [Nonempty I] [Nonempty R]
    (M : ClassicalAccess.Model Ω (Fin u) I R (Cell W n) qXOF L B δ₁)
    (sample : W → Residue d) (hbd : bits ≤ d)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (hf : M.failure = Shift.Frodo.failure sample bits)
    (reported : Matches M sample f) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    ClassicalAccess.referenceRate M =
      expect (STEventTrace.keys P.keygen u)
        (fun ks => ∑ i, averaged f (pub ks) i * GHS5.singleWorst P (ks i)) := by
  intro P
  have hr (A : Mat d n n) (v : Cell W n) :
      GHS5.singleWorst P (keyPair sample A v.1) = M.p v := by
    rw [ClassicalFresh.single_eq sample hbd word, ← M.rate, hf]
    exact (Shift.Frodo.raw_fresh bits word v).symm
  rw [reference_split, Frodo.Security.GHSFrodo.ClassicalFresh.key_average]
  conv_rhs => rw [mean_comm]
  refine GHS25.Selector.SeedPrefix.mean_congr ?_
  intro v
  let pk (A : Fin u → Mat d n n) := fun i => (keyPair sample (A i) (v i).1).1
  have same (i : Fin u) :
      mean (fun T : Table W I R n => Seed.E M.μ (fun w =>
        M.choose w v (fun a => T (.inl a)) (fun r => T (.inr r)) i)) =
      mean (fun A => averaged f (pk A) i) := by
    trans mean (fun T : Table W I R n => fromTapes sample f T v i)
    · exact GHS25.Selector.SeedPrefix.mean_congr (fun T => reported T v i)
    unfold fromTapes
    rw [mean_comm]
    rfl
  simp only [Seed.select, Seed.E_sum, Seed.E_mul, hr]
  simp only [← GHS25.Selector.SeedPrefix.unif_E, Seed.E_sum, Seed.E_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * M.p (v i)) (by
    rw [GHS25.Selector.SeedPrefix.unif_E, GHS25.Selector.SeedPrefix.unif_E]; exact same i)

namespace Procedure
variable {extra : ℕ}
    (proc : Procedure Ω I R (Cell W n) (PKE.Design d n) (Fin u) qXOF extra)

private theorem average_valid (pk : Fin u → PKE.Design d n) :
    Seed.IsSelection (averaged proc.output pk) := by
  constructor
  · intro i
    unfold averaged output
    rw [← GHS25.Selector.SeedPrefix.unif_E]
    apply Seed.E_nonneg
    intro T
    exact Seed.E_nonneg _ (fun w => ((proc.path w pk).valid _ _).nonneg i)
  · unfold averaged output
    simp only [← GHS25.Selector.SeedPrefix.unif_E, ← Seed.E_sum]
    apply le_trans _ (Seed.E_const (Shift.Law.uniform (Table W I R n)) 1).le
    apply Seed.E_mono
    intro T
    apply le_trans _ (Seed.E_const proc.μ 1).le
    exact Seed.E_mono _ (fun w => ((proc.path w pk).valid _ _).total)

/-- Run the procedure with its original coins and one independent
persistent table. No independent choice of a fresh selection rule. -/
def rule : Shift.Frodo.Rule (Fin u) d n :=
  ClassicalFresh.rule (averaged proc.output) (fun pk => (proc.average_valid pk).nonneg)
    (fun pk => (proc.average_valid pk).total)

theorem selected_rate [Nonempty I] [Nonempty R] [NeZero u]
    (noise : ClassicalAccess.Noise (Fin u) (Cell W n) B δ₁) (fit : Fin u ↪ I)
    (sample : W → Residue d)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hf : noise.failure = Shift.Frodo.failure sample bits)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (reported : ∀ T pk i, proc.output T pk i = f T pk i)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (plain : columnGap χ (proc.rule.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, columnGap χ
      ((proc.rule.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    mean (fun T => expect (STEventTrace.keys (P T).keygen u)
      (fun ks => ∑ i, f T (pub ks) i * GHS5.singleWorst (P T) (ks i))) ≤
    ClassicalAccess.price u (Fintype.card I) (Fintype.card R) qXOF
      (min (Fintype.card R) (qXOF + extra)) B δ₁ e (F.estimate n).delta := by
  intro P
  let M := proc.model noise fit sample
  refine (path_rate_eq M sample F.width.le f hf
    (proc.matches noise fit sample f reported)).trans_le ?_
  apply (ClassicalAccess.transfer M).trans
  conv_lhs => rw [Fintype.card_fin]
  unfold ClassicalAccess.price
  refine add_le_add ?_ le_rfl
  rw [reference_eq M sample F.width.le word proc.output hf
    (proc.matches noise fit sample proc.output (fun _ _ _ => rfl))]
  exact ClassicalFresh.selected_rate_lwe sample word (averaged proc.output)
    (fun pk => (proc.average_valid pk).nonneg) (fun pk => (proc.average_valid pk).total)
    F plain shifted

end Procedure
end
end Frodo.Security.GHSFrodo.ClassicalTable
