import Selector.ClassicalFresh
import Selector.Actual

/-!
# Classical public selection with an ideal tagged expansion table

The public weights may depend on the shared table. Condition on the table
and all key labels before averaging over public matrices. The remaining
failure probability for each key is its empirical rate on the same table.
-/

open Frodo.Algebraic
open GHS25.Selector
open GHS25.Selector.Shift.Frodo (Rule keyTapes encBlock decBlock)
open scoped Classical

namespace Frodo.Security.GHSFrodo.ClassicalTable
open UCCAAverage (expect)
open DeferredSampling (mean mean_comm mean_prod)
open GHS.Extract (pub)
open GHS.Theorem8.Duplicate (bind_expect pure_expect)
open private GHS.Extract.draw_expect from SecurityProofs.GHS.KeyLaw
open private ClassicalFresh.draw_vector ClassicalFresh.split_vector from Selector.ClassicalFresh
open private GHS25.Selector.SeedPrefix.unif_E GHS25.Selector.SeedPrefix.mean_congr
  from Selector.Actual
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {Ω I R H W : Type} [Fintype Ω] [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    [Fintype H] [Fintype W] [Nonempty W]
    {d n u bits grid qXOF : ℕ} {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

omit [Fintype R] [Nonempty R] [Fintype W] [Nonempty W] in
private theorem key_average (sample : W → Residue d) (bits : ℕ) (T : Table W I R n)
    (g : (Fin u → PKE.Design d n × Mat d n 8) → ℝ) :
    expect (STEventTrace.keys
      (shortScheme sample (encBlock d bits) (decBlock d bits) T).keygen u) g =
    mean (fun k : Fin u → I => mean (fun A : Fin u → Mat d n n =>
      g (fun i => keyPair sample (A i) (T (.inl (k i))).1))) := by
  let key (x : Mat d n n × I) := keyPair sample x.1 (T (.inl x.2)).1
  let P := shortScheme sample (encBlock d bits) (decBlock d bits) T
  have law (F : PKE.Design d n × Mat d n 8 → ℝ) :
      expect P.keygen F = mean (fun x => F (key x)) := by
    simp only [P, shortScheme, bind_expect, pure_expect, GHS.Extract.draw_expect, key, mean_prod]
  rw [ClassicalFresh.draw_vector P.keygen key law, ClassicalFresh.split_vector, mean_comm]

/-- Public output probabilities for fixed key tapes and a fixed expansion
table. The matrices are averaged independently of the supplied tapes. -/
def fromTapes (sample : W → Residue d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (T : Table W I R n) (v : Fin u → Cell W n) (i : Fin u) : ℝ :=
  mean (fun A : Fin u → Mat d n n =>
    f T (fun j => (keyPair sample (A j) (v j).1).1) i)

/-- The probability of reporting user i given T and the key labels k.
All selector randomness is already integrated into the public weights f. -/
def publicOutput (sample : W → Residue d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (T : Table W I R n) (k : Fin u → I) (i : Fin u) : ℝ :=
  fromTapes sample f T (fun j => T (.inl (k j))) i

private theorem average_report {A J : Type} [Fintype A] [Nonempty A] [Fintype J]
    (risk : J → ℝ) (f : A → J → ℝ)
    (μ : Seed.Law Ω) (out : Ω → J → ℝ)
    (same : ∀ j, Seed.E μ (fun w => out w j) = mean (fun a => f a j)) :
    mean (fun a => ∑ j, f a j * risk j) = Seed.E μ (fun w => Seed.select (out w) risk) := by
  rw [← GHS25.Selector.SeedPrefix.unif_E]
  simp only [Seed.select, Seed.E_sum, Seed.E_mul]
  simp only [same, GHS25.Selector.SeedPrefix.unif_E]

omit [Fintype W] [Nonempty W] in
/-- Both access models report a user at fixed table and key labels.
Average over the public matrices once, independently of how the report
is generated or how its lookup budget is certified. -/
private theorem selected_average (sample : W → Residue d) (hbd : bits ≤ d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    {failure : Cell W n → Cell W n → ℝ}
    (hf : failure = Shift.Frodo.failure sample bits)
    (μ : Seed.Law Ω) (T : Table W I R n) (out : (Fin u → I) → Ω → Fin u → ℝ)
    (reported : ∀ k i, Seed.E μ (fun w => out k w i) = publicOutput sample f T k i) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    expect (STEventTrace.keys (P T).keygen u)
      (fun ks => ∑ i, f T (pub ks) i * GHS5.singleWorst (P T) (ks i)) =
    mean (fun k => Seed.E μ (fun w =>
      Seed.select (out k w) (fun i => Seed.empirical fun y =>
        failure (T (.inl (k i))) (T (.inr y))))) := by
  intro P
  subst failure
  refine Eq.trans (key_average sample bits T (fun ks =>
    ∑ i, f T (pub ks) i * GHS5.singleWorst (P T) (ks i))) ?_
  refine GHS25.Selector.SeedPrefix.mean_congr ?_
  intro k
  let v := fun i => T (.inl (k i))
  let r (i : Fin u) := Seed.empirical (fun y : R => Shift.Frodo.failure sample bits (v i) (T (.inr y)))
  let keys (A : Fin u → Mat d n n) (i : Fin u) := keyPair sample (A i) (v i).1
  refine Eq.trans ?_ (average_report r (fun A => f T (pub (keys A))) μ (out k) (reported k))
  refine GHS25.Selector.SeedPrefix.mean_congr ?_
  intro A
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => f T (pub (keys A)) i * z)
    (Shift.Frodo.singleWorst_eq sample hbd T (A i) (v i))

/-- The matching condition uses only output probabilities, with no
weighting by secret error rates. Repeated key labels are included. -/
theorem rate_eq (model : SeedPrefix.Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (sample : W → Residue d) (hbd : bits ≤ d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (hf : model.failure = Shift.Frodo.failure sample bits)
    (reported : ∀ (T : Table W I R n) (k : Fin u → I) (i : Fin u),
      Seed.E model.μ (fun w => SeedPrefix.choose model w (fun j => T (.inl (k j)))
        (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
      publicOutput sample f T k i) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    mean (fun T => expect (STEventTrace.keys (P T).keygen u)
      (fun ks => ∑ i, f T (pub ks) i * GHS5.singleWorst (P T) (ks i))) =
      SeedPrefix.actualRate model := by
  intro P
  refine Eq.trans ?_ (SeedPrefix.labels_mean model)
  refine GHS25.Selector.SeedPrefix.mean_congr ?_
  intro T
  refine Eq.trans (selected_average sample hbd f hf model.μ T
    (fun k w => SeedPrefix.choose model w (fun i => T (.inl (k i)))
      (fun a => T (.inl a)) (fun y => T (.inr y))) (reported T)) ?_
  exact GHS25.Selector.SeedPrefix.mean_congr (fun k => rfl)

/-- A shared-table bound with the original public prefix cap. The single
lookup table used by the selector, the keys and the encryption noise
is averaged only after the public rule has been applied. -/
theorem selected_rate_lwe [NeZero u]
    (model : SeedPrefix.Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (sample : W → Residue d)
    (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hf : model.failure = Shift.Frodo.failure sample bits)
    (reported : ∀ (T : Table W I R n) (k : Fin u → I) (i : Fin u),
      Seed.E model.μ (fun w => SeedPrefix.choose model w (fun j => T (.inl (k j)))
        (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
      publicOutput sample f T k i)
    (Q : Rule (Fin u) d n)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (publicLaw : ∀ v i, SeedPrefix.mass model v i =
      ((Shift.Law.uniform (Shift.Frodo.Design (Residue d) n)).iid (Fin u)).avg
        (fun A => Q.choose A ((Q.experiment χ).columns A
          (SeedPrefix.tapes (keyTapes sample) v)) i))
    (plain : Shift.Frodo.columnGap χ (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, Shift.Frodo.columnGap χ
      ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    mean (fun T => expect (STEventTrace.keys (P T).keygen u)
      (fun ks => ∑ i, f T (pub ks) i * GHS5.singleWorst (P T) (ks i))) ≤
    SeedPrefix.price u (Fintype.card I) (Fintype.card R) qXOF B δ₁ e (F.estimate n).delta :=
  (rate_eq model sample F.width.le f hf reported).trans_le
    (SeedPrefix.selectedRate_bound model Q F
      (SeedPrefix.Public.frodo model Q word F.symm hf publicLaw) plain shifted)

end
end Frodo.Security.GHSFrodo.ClassicalTable
