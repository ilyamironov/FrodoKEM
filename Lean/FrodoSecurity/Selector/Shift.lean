import Selector.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
The two one-column LWE tests. The public simulation, including its quantum
operations and its own independent auxiliary randomness, is represented by
its conditional distribution of outputs given all the public keys. Unused
mass means abstention. The experiment never discloses the target indices.

Use I for the users, C for the columns, M for the public matrix space,
X for one secret/error column pair and Y for a public column. Frodo takes
C = Fin 8 and the additive response map φ A (s,e) = A s + e modulo q.
-/
noncomputable section
namespace GHS25.Selector.Shift

structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

def avg (p : Law α) (f : α → ℝ) : ℝ := ∑ x, p.mass x * f x

def uniform (α : Type*) [Fintype α] [Nonempty α] : Law α where
  mass _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  total := by
    have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    simp [h.ne']

theorem avg_const (p : Law α) (z : ℝ) : p.avg (fun _ => z) = z := by
  simp only [avg, ← Finset.sum_mul, p.total, one_mul]

theorem avg_mul (p : Law α) (f : α → ℝ) (z : ℝ) :
    p.avg f * z = p.avg (fun x => f x * z) := by
  simp only [avg, Finset.sum_mul, mul_assoc]

theorem avg_mono (p : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem avg_bounds (p : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ p.avg f ∧ p.avg f ≤ 1 := by
  constructor
  · simpa only [avg_const] using p.avg_mono (f := fun _ => 0) (fun x => (h x).1)
  · simpa only [avg_const] using p.avg_mono (g := fun _ => 1) (fun x => (h x).2)

theorem avg_comm (p : Law α) (q : Law β) (f : α → β → ℝ) :
    p.avg (fun x => q.avg (fun y => f x y)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private theorem cross {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : Law α) (q : Law β) (r : Law γ) (F : α → β → γ → ℝ) :
    p.avg (fun x => q.avg (fun a => r.avg (fun i => F x a i))) =
    r.avg (fun i => q.avg (fun a => p.avg (fun x => F x a i))) := by
  rw [avg_comm p q]
  apply Eq.trans _ (avg_comm q r (fun a i => p.avg (fun x => F x a i)))
  exact congrArg (avg q) (funext fun a => avg_comm p r (fun x i => F x a i))

variable [DecidableEq ι]

def iid (p : Law α) (ι : Type*) [Fintype ι] [DecidableEq ι] : Law (ι → α) where
  mass t := ∏ i, p.mass (t i)
  nonneg t := Finset.prod_nonneg fun i _ => p.nonneg (t i)
  total := by
    rw [← Fintype.prod_sum (fun (_ : ι) (x : α) => p.mass x)]
    simp [p.total]

private def swap (i : ι) : (α × (ι → α)) ≃ (α × (ι → α)) where
  toFun z := (z.2 i, Function.update z.2 i z.1)
  invFun z := (z.2 i, Function.update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

private theorem swap_mass (p : Law α) (i : ι) (t : ι → α) (x : α) :
    p.mass x * (p.iid ι).mass t =
      p.mass (t i) * (p.iid ι).mass (Function.update t i x) := by
  change p.mass x * ∏ j, p.mass (t j) =
    p.mass (t i) * ∏ j, p.mass (Function.update t i x j)
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  rw [← Finset.mul_prod_erase _ (fun j => p.mass (t j)) hi,
      ← Finset.mul_prod_erase _ (fun j => p.mass (Function.update t i x j)) hi,
      Function.update_self, mul_left_comm]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Resampling one coordinate of an independent vector preserves its law. -/
theorem resample (p : Law α) (i : ι) (f : (ι → α) → ℝ) :
    p.avg (fun x => (p.iid ι).avg (fun t => f (Function.update t i x))) =
      (p.iid ι).avg f := by
  have eq := (swap (α := α) i).sum_comp
    (fun z => p.mass z.1 * ((p.iid ι).mass z.2 * f z.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  conv_rhs => rw [← p.avg_const ((p.iid ι).avg f)]
  simp only [avg, Finset.mul_sum]
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  change p.mass x * ((p.iid ι).mass t * f (Function.update t i x)) =
    p.mass (t i) * ((p.iid ι).mass (Function.update t i x) * f (Function.update t i x))
  rw [← mul_assoc, swap_mass, mul_assoc]

end Law

open Law

variable {I C M X Y : Type*} [Fintype I] [Fintype C] [Fintype M] [Fintype X]

/-- The conditional output mass of the selector depends only on public data.
The embedded matrix and column have the same types as the other entries. -/
structure Experiment (I C M X Y : Type*) [Fintype I] [Fintype X] where
  χ : Law X
  φ : M → X → Y
  choose : (I → M) → (I × C → Y) → I → ℝ
  choose_nonneg : ∀ A B i, 0 ≤ choose A B i
  choose_total : ∀ A B, ∑ i, choose A B i ≤ 1

namespace Experiment
variable [Nonempty I] [Nonempty C] [Nonempty M] [DecidableEq I] [DecidableEq C]
variable (E : Experiment I C M X Y)

def columns (A : I → M) (t : I × C → X) (j : I × C) : Y :=
  E.φ (A j.1) (t j)

/-- A decision test with a single external challenge (a,y). All other
columns of the chosen user are generated under the same matrix a. -/
def test (a : M) (y : Y) : ℝ :=
  (uniform I).avg fun i => (uniform C).avg fun c =>
    ((uniform M).iid I).avg fun A => (E.χ.iid (I × C)).avg fun t =>
      let A' := Function.update A i a
      E.choose A' (Function.update (E.columns A' t) (i,c) y) i

/-- Conditional acceptance probability for one fixed noise tape x. -/
def K (x : X) : ℝ := (uniform M).avg fun a => E.test a (E.φ a x)

theorem test_bounds (a : M) (y : Y) : 0 ≤ E.test a y ∧ E.test a y ≤ 1 := by
  unfold test
  refine avg_bounds _ (fun i => avg_bounds _ (fun c => avg_bounds _ (fun A =>
    avg_bounds _ (fun t => ?_))))
  exact ⟨E.choose_nonneg _ _ _, (Finset.single_le_sum
    (fun j _ => E.choose_nonneg _ _ j) (Finset.mem_univ i)).trans (E.choose_total _ _)⟩

theorem K_bounds (x : X) : 0 ≤ E.K x ∧ E.K x ≤ 1 :=
  avg_bounds _ fun a => E.test_bounds a _

theorem weighted_identity (f : X → ℝ) :
    ∑ x, E.χ.mass x * E.K x * f x =
      (uniform I).avg fun i => (uniform C).avg fun c =>
        ((uniform M).iid I).avg fun A => (E.χ.iid (I × C)).avg fun t =>
          E.choose A (E.columns A t) i * f (t (i,c)) := by
  let g (x : X) (a : M) (i : I) (c : C) (A : I → M) (t : I × C → X) :=
    let A' := Function.update A i a
    E.choose A' (Function.update (E.columns A' t) (i,c) (E.φ a x)) i * f x
  calc
    _ = E.χ.avg (fun x => (uniform M).avg fun a => (uniform I).avg fun i =>
          (uniform C).avg fun c => ((uniform M).iid I).avg fun A =>
          (E.χ.iid (I × C)).avg fun t => g x a i c A t) := by
      simp only [mul_assoc, K, test, g, avg, Finset.sum_mul]
    _ = _ := by
      rw [cross E.χ (uniform M) (uniform I)]
      apply congrArg (avg (uniform I))
      funext i
      rw [cross (uniform M) E.χ (uniform C)]
      apply congrArg (avg (uniform C))
      funext c
      rw [avg_comm E.χ (uniform M), ← resample (uniform M) i]
      apply congrArg (avg (uniform M))
      funext a
      rw [avg_comm E.χ ((uniform M).iid I)]
      apply congrArg (avg ((uniform M).iid I))
      funext A
      rw [← resample E.χ (i,c)]
      apply congrArg (avg E.χ)
      funext x
      apply congrArg (avg (E.χ.iid (I × C)))
      funext t
      have ht : E.columns (Function.update A i a) (Function.update t (i,c) x) =
          Function.update (E.columns (Function.update A i a) t) (i,c) (E.φ a x) := by
        funext j
        by_cases h : j = (i,c)
        · subst j
          simp [columns]
        · simp [columns, Function.update_of_ne h]
      simp only [g, ht, Function.update_self]

/-- The honest experiment has no dependence on the embedding index. This
bound holds even if the selector always chooses a particular user. -/
theorem ordinary_le : E.χ.avg E.K ≤ 1 / (Fintype.card I : ℝ) := by
  have wid := E.weighted_identity (fun _ => 1)
  simp only [mul_one] at wid
  unfold avg at *
  -- Reorder the honest draws before the uniform user.
  change (∑ x, E.χ.mass x * E.K x) ≤ _
  rw [wid]
  let F (i : I) (A : I → M) (t : I × C → X) := E.choose A (E.columns A t) i
  change (uniform I).avg (fun i => (uniform C).avg (fun _ =>
    ((uniform M).iid I).avg (fun A => (E.χ.iid (I × C)).avg (fun t => F i A t)))) ≤ _
  simp only [avg_const]
  rw [cross (uniform I) ((uniform M).iid I) (E.χ.iid (I × C))]
  conv_rhs => rw [← (E.χ.iid (I × C)).avg_const (1 / (Fintype.card I : ℝ))]
  apply avg_mono
  intro t
  conv_rhs => rw [← ((uniform M).iid I).avg_const (1 / (Fintype.card I : ℝ))]
  apply avg_mono
  intro A
  change (∑ i, 1 / (Fintype.card I : ℝ) * E.choose A (E.columns A t) i) ≤ _
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (E.choose_total _ _)

variable [AddCommGroup X] [AddCommGroup Y] [Fintype Y]

/-- The second test draws fresh shifts and adds their public response. -/
def shiftedTest (D : Law X) (a : M) (y : Y) : ℝ :=
  D.avg (fun d => E.test a (y + E.φ a d))

/-- A gap between absolute probabilities, twice the corresponding win bias. -/
def gap (T : M → Y → ℝ) : ℝ :=
  |E.χ.avg (fun x => (uniform M).avg (fun a => T a (E.φ a x))) -
   (uniform M).avg (fun a => (uniform Y).avg (fun y => T a y))|

omit [AddCommGroup X] in
/-- This equality uses a permutation of uniform responses for each fixed a,d. -/
theorem shifted_uniform (D : Law X) (a : M) :
    (uniform Y).avg (E.shiftedTest D a) = (uniform Y).avg (E.test a) := by
  unfold shiftedTest
  rw [avg_comm]
  conv_rhs => rw [← D.avg_const ((uniform Y).avg (E.test a))]
  apply congrArg (avg D)
  funext d
  exact Equiv.sum_comp (Equiv.addRight (E.φ a d))
    (fun y => (1 / (Fintype.card Y : ℝ)) * E.test a y)

end Experiment

/-- The probability mass after adding an independent shift. -/
def conv {X : Type*} [Fintype X] [AddCommGroup X] (p d : X → ℝ) (z : X) : ℝ :=
  ∑ x, p x * d (z - x)

theorem conv_sum {X : Type*} [Fintype X] [AddCommGroup X]
    (p d : X → ℝ) (f : X → ℝ) :
    ∑ z, conv p d z * f z = ∑ x, p x * ∑ y, d y * f (x + y) := by
  simp only [conv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => p x * d (z - x) * f z)]
  simp [Finset.mul_sum, mul_assoc]

/-- Independence across the secret and error coordinates is preserved.
Use ι = Fin (2*n) and the symmetric shift law at the chosen frequency. -/
theorem conv_product {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [AddCommGroup X] (p d : X → ℝ) (z : ι → X) :
    ∑ x : ι → X, (∏ i, p (x i)) * (∏ i, d (z i - x i)) =
      ∏ i, conv p d (z i) := by
  unfold conv
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

namespace Experiment

variable [Nonempty I] [Nonempty C] [Nonempty M] [DecidableEq I] [DecidableEq C]
    [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (E : Experiment I C M X Y)

omit [Fintype Y] in
/-- The shifted test on normal LWE samples implements the product
convolution. The challenge itself always has the original law. -/
theorem shifted_real (D : Law X) (hφ : ∀ a x d, E.φ a (x + d) = E.φ a x + E.φ a d) :
    E.χ.avg (fun x => (uniform M).avg (fun a => E.shiftedTest D a (E.φ a x))) =
      ∑ z, conv E.χ.mass D.mass z * E.K z := by
  rw [conv_sum]
  change _ = E.χ.avg (fun x => D.avg (fun d => E.K (x + d)))
  apply congrArg (avg E.χ)
  funext x
  unfold shiftedTest K
  rw [avg_comm]
  simp only [hφ]

/-- A public filter may have a tighter mass bound than the reciprocal user count. -/
theorem shifted_le_of_mass (D : Law X) {e b : ℝ}
    (hmass : E.χ.avg E.K ≤ b)
    (hφ : ∀ a x d, E.φ a (x + d) = E.φ a x + E.φ a d)
    (hbase : E.gap E.test ≤ e) (hshift : E.gap (E.shiftedTest D) ≤ e) :
    ∑ z, conv E.χ.mass D.mass z * E.K z ≤ b + 2 * e := by
  have h₁ := (abs_le.mp hbase).1
  have h₂ := (abs_le.mp hshift).2
  rw [shifted_real E D hφ] at h₂
  simp only [E.shifted_uniform D] at h₂
  change -e ≤ E.χ.avg E.K - (uniform M).avg (fun a => (uniform Y).avg (E.test a)) at h₁
  linarith only [h₁, h₂, hmass]

/-- Exactly two distinguishing gaps are needed at the chosen frequency.
Both tests sample user and column internally. The hypotheses are on signed
averages before taking absolute values. -/
theorem shifted_le (D : Law X) {e : ℝ}
    (hφ : ∀ a x d, E.φ a (x + d) = E.φ a x + E.φ a d)
    (hbase : E.gap E.test ≤ e) (hshift : E.gap (E.shiftedTest D) ≤ e) :
    ∑ z, conv E.χ.mass D.mass z * E.K z ≤ 1 / (Fintype.card I : ℝ) + 2 * e :=
  E.shifted_le_of_mass D E.ordinary_le hφ hbase hshift

end Experiment
end GHS25.Selector.Shift
