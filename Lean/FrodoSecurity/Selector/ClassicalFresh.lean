import Selector.Concrete
import SecurityProofs.GHS.BoundedComposition
import SecurityProofs.GHS.KeyLaw

/-!
# Public selection under classical fresh-word Frodo key generation

Any subdistribution on users computed from the public keys determines
a one-column selection rule. The probability of failure of the selected
key agrees exactly with the risk of that rule on the signed noise tapes.
-/

open Frodo.Algebraic
open GHS25.Selector
open GHS25.Selector.Shift
open GHS25.Selector.Shift.Frodo (Rule keyTapes encBlock decBlock)
open scoped Classical GHS25.Selector.Shift.Frodo

namespace Frodo.Security.GHSFrodo.ClassicalFresh
open UCCAAverage (expect)
open DeferredSampling (mean mean_const mean_prod mean_reindex)
open GHS.Extract (pub)
open private GHS.Extract.draw_expect GHS.Extract.mean_cases from SecurityProofs.GHS.KeyLaw
open GHS.Theorem8.Duplicate (bind_expect pure_expect)
open private GHS25.Selector.Shift.Frodo.uniform_array from Selector.TapeLaw
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

private theorem mean_uniform {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    mean f = (Law.uniform X).avg f := by
  simp only [mean, Law.avg, Law.uniform, ← Finset.mul_sum, div_eq_inv_mul, mul_one]

/-- Independent key generations can be implemented by applying one
deterministic function to each coordinate of a uniform tape. -/
private theorem draw_vector {PK SK X : Type} [Fintype PK] [Fintype SK] [Fintype X] [Nonempty X]
    (d : ProbComp (PK × SK)) (key : X → PK × SK)
    (law : ∀ F, expect d F = mean (fun x => F (key x)))
    (u : ℕ) (g : (Fin u → PK × SK) → ℝ) :
    expect (STEventTrace.keys d u) g = mean (fun v : Fin u → X => g (fun i => key (v i))) := by
  induction u with
  | zero =>
    rw [STEventTrace.keys, pure_expect]
    have he (v : Fin 0 → X) : (fun i => key (v i)) = Fin.elim0 := funext fun i => i.elim0
    simp only [he, mean_const]
  | succ n ih =>
    rw [STEventTrace.keys, bind_expect, law]
    conv_rhs => rw [← GHS.Extract.mean_cases]
    apply congrArg mean
    funext x
    rw [bind_expect]
    simp only [pure_expect]
    rw [ih]
    apply congrArg mean
    funext v
    apply congrArg g
    funext i
    cases i using Fin.cases <;> simp

private theorem split_vector {X Y : Type} [Fintype X] [Fintype Y] (u : ℕ)
    (g : (Fin u → X × Y) → ℝ) :
    mean g = mean (fun x : Fin u → X => mean (fun y : Fin u → Y => g (fun i => (x i, y i)))) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin u) (fun _ => X) (fun _ => Y)
  rw [← mean_reindex e.symm g, mean_prod]
  rfl

variable {d n u bits grid : ℕ} {W : Type} [Fintype W] [Nonempty W]
    {χ : Law (Residue d)}

/-- Interpret public weights on the key vector as a public rule on the
matrices and their ordered columns. -/
def rule (f : (Fin u → PKE.Design d n) → Fin u → ℝ)
    (nonneg : ∀ pk i, 0 ≤ f pk i) (total : ∀ pk, ∑ i, f pk i ≤ 1) :
    Rule (Fin u) d n where
  choose A Y := f (fun i => (A i, fun j => Y (i,j)))
  nonneg _ _ := nonneg _
  total _ _ := total _

private theorem key_average (sample : W → Residue d) (bits : ℕ)
    (g : (Fin u → PKE.Design d n × Mat d n 8) → ℝ) :
    expect (STEventTrace.keys (scheme n sample (encBlock d bits) (decBlock d bits)).keygen u) g =
    mean (fun A : Fin u → Mat d n n =>
      mean (fun v : Fin u → Cell W n => g (fun i => keyPair sample (A i) (v i).1))) := by
  let k (x : Mat d n n × Cell W n) := keyPair sample x.1 x.2.1
  let P := scheme n sample (encBlock d bits) (decBlock d bits)
  have law (F : PKE.Design d n × Mat d n 8 → ℝ) :
      expect P.keygen F = mean (fun x => F (k x)) := by
    simp only [P, scheme, bind_expect, pure_expect, GHS.Extract.draw_expect, k, Cell, mean_prod, mean_const]
  rw [draw_vector P.keygen k law, split_vector]

/-- The fresh encryption law is the second projection of a uniform raw
cell. The unused first projection drops out of the expectation. -/
theorem single_eq (sample : W → Residue d) (hbd : bits ≤ d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (A : Mat d n n) (v : Cell W n) :
    GHS5.singleWorst (scheme n sample (encBlock d bits) (decBlock d bits))
        (keyPair sample A v.1) =
      Shift.Frodo.keyRate χ (Shift.Frodo.decode d bits) (keyTapes sample v) := by
  let T : Table W Unit (Coins W n) n := Sum.elim (fun _ => v) (fun r => (v.1, r))
  refine Eq.trans (Shift.Frodo.singleWorst_eq sample hbd T A v) ?_
  refine Eq.trans ?_ (Shift.Frodo.raw_fresh bits word v)
  change mean (fun r : Coins W n => Shift.Frodo.failure sample bits v (v.1,r)) =
    (Law.uniform (Cell W n)).avg (Shift.Frodo.failure sample bits v)
  rw [← mean_uniform, mean_prod]
  exact (mean_const (X:=KeyCoins W n) _).symm

private theorem flatten {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] (μ : Law X) (g : (I × J → X) → ℝ) :
    ((μ.iid J).iid I).avg (fun z => g (fun j => z j.1 j.2)) =
      (μ.iid (I × J)).avg g := by
  let e := Equiv.curry I J X
  unfold Law.avg
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Law.iid, Fintype.prod_prod_type]
  rfl

private theorem tape_average (sample : W → Residue d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (g : Tapes (Fin u) (Residue d) (n+n) → ℝ) :
    mean (fun v : Fin u → Cell W n => g (SeedPrefix.tapes (keyTapes sample) v)) =
      ((χ.iid (Fin (n+n))).iid (Fin u × Fin 8)).avg g := by
  rw [mean_uniform, ← GHS25.Selector.Shift.Frodo.uniform_array]
  refine Eq.trans ?_ (flatten (χ.iid (Fin (n+n))) g)
  exact (Shift.Frodo.key_law n word symm).array (ι := Fin u)
    (fun z => g (fun j => z j.1 j.2))

/-- Condition on the raw key tapes. Each user contributes one public
matrix and eight signed noise columns to the selection experiment. -/
theorem risk_eq (sample : W → Residue d) (hbd : bits ≤ d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (f : (Fin u → PKE.Design d n) → Fin u → ℝ)
    (nonneg : ∀ pk i, 0 ≤ f pk i) (total : ∀ pk, ∑ i, f pk i ≤ 1) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    expect (STEventTrace.keys P.keygen u)
        (fun ks => ∑ i, f (pub ks) i * GHS5.singleWorst P (ks i)) =
      ((rule f nonneg total).experiment χ).risk (Shift.Frodo.p χ bits) := by
  dsimp only
  rw [key_average, Experiment.risk, GHS25.Selector.Shift.Frodo.uniform_array, ← mean_uniform]
  apply congrArg mean
  funext A
  refine Eq.trans ?_ (tape_average (u := u) (n := n) sample word symm
    (fun t => ∑ i, (rule f nonneg total).choose A
      (((rule f nonneg total).experiment χ).columns A t) i * Shift.Frodo.p χ bits t i))
  apply congrArg mean
  funext v
  apply Finset.sum_congr rfl
  intro i _
  rw [single_eq sample hbd word]
  apply congrArg (fun z => z * Shift.Frodo.p χ bits (SeedPrefix.tapes (keyTapes sample) v) i)
  apply congrArg (fun pk => f pk i)
  funext j
  apply Prod.ext
  · rfl
  · funext c
    exact (Shift.Frodo.signed_response (n:=n) (A j)
      (sample ∘ ((v j).1 c).1) (sample ∘ ((v j).1 c).2)).symm

/-- An arbitrary public subdistribution, including abstention, pays the
same one-column LWE loss as the signed-tape selection experiment. -/
theorem selected_rate_lwe [NeZero u] {e : ℝ} (sample : W → Residue d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (f : (Fin u → PKE.Design d n) → Fin u → ℝ)
    (nonneg : ∀ pk i, 0 ≤ f pk i) (total : ∀ pk, ∑ i, f pk i ≤ 1)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (plain : Shift.Frodo.columnGap χ ((rule f nonneg total).experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, Shift.Frodo.columnGap χ
      (((rule f nonneg total).experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    expect (STEventTrace.keys P.keygen u)
        (fun ks => ∑ i, f (pub ks) i * GHS5.singleWorst P (ks i)) ≤
      (1 + 2 * (u : ℝ) * e) * (F.estimate n).delta := by
  refine (risk_eq sample F.width.le word F.symm f nonneg total).trans_le ?_
  simpa only [Fintype.card_fin] using
    (Shift.Frodo.selected_rate_lwe (rule f nonneg total) F plain shifted)

end
end Frodo.Security.GHSFrodo.ClassicalFresh
