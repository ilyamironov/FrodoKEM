import Selector.GaussianProductBase
import Selector.GaussianMomentsData
import Selector.Shift
import Mathlib.Algebra.BigOperators.Fin

/-! # Translating an integer noise tape

Pushing an iid integer law through a finite alphabet and running a tester
commutes with forming the product. For a public-column test one can apply
an independent shift *after* the challenge was drawn. -/
namespace Frodo.Security.Gaussian
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {N : ℕ} {K : (Fin N → ℤ) → ℝ} {ψ : ℤ → ℝ}

theorem prob_push {X : Type} [Fintype X] [DecidableEq X] (f : ℤ → X) (T : (Fin N → X) → ℝ)
    (P : ℤ → ℝ) (p : X → ℝ) (s : Finset ℤ) (supp : ∀ x ∉ s, P x = 0)
    (mass : ∀ y, p y = ∑ i ∈ s, if f i = y then P i else 0) :
    prob N (fun x => T (fun i => f (x i))) P = ∑ z, (∏ i, p (z i)) * T z := by
  let map : (Fin N → ↥s) → Fin N → ℤ := fun a i => a i
  have inj : Function.Injective map := fun a b h => funext fun i => Subtype.ext (congrFun h i)
  unfold prob
  rw [tsum_eq_sum (s:=univ.image map), sum_image inj.injOn]
  · have prod (z : Fin N → X) : (∏ i, p (z i)) =
        ∑ a : Fin N → ↥s, if (fun i => f (a i)) = z then ∏ i, P (a i) else 0 := by
      have mass' (y) : p y = ∑ i : ↥s, if f i = y then P i else 0 :=
        (mass y).trans (Finset.sum_finset_coe (fun i => if f i = y then P i else 0) s).symm
      simp_rw [mass']
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro a _
      rw [Fintype.prod_ite_zero]
      by_cases e : (fun i => f (a i)) = z
      · subst z; simp
      · have ne : ¬ (∀ i, f (a i) = z i) := fun h => e (funext h)
        simp [ne,e]
    simp only [prod, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by simp [map, mul_comm]
  · intro x hx
    have h : ∃ i, x i ∉ s := by
      by_contra! h
      exact hx (mem_image.mpr ⟨fun i => ⟨x i,h i⟩, mem_univ _,rfl⟩)
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (supp _ hi),mul_zero]

def moved (N : ℕ) (K : (Fin N → ℤ) → ℝ) (ψ : ℤ → ℝ) (v : Fin N → ℤ) : ℝ :=
  prob N (fun x => K (x + v)) ψ

theorem move_hasSum (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hp : ∀ i, 0 ≤ ψ i) (hs : Summable ψ) (v : Fin N → ℤ) :
    HasSum (fun x => K x * ∏ i, ψ (x i - v i)) (moved N K ψ v) := by
  apply (Equiv.addRight v).hasSum_iff.mp
  simp only [Function.comp_def, Equiv.coe_addRight, Pi.add_apply, add_sub_cancel_right]
  exact (summable_prob (K:=fun x => K (x+v)) (fun x => hk _) (fun x => hk1 _) hp hs).hasSum

def singleShift {N : ℕ} (i : Fin N) (d : ℤ) : Fin N → ℤ :=
  fun j => if j = i then d else 0

theorem single_hasSum (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hp : ∀ i, 0 ≤ ψ i) (hs : Summable ψ) (i : Fin N) (d : ℤ) :
    HasSum (fun x => K x * (ψ (x i - d) * ∏ j ∈ univ.erase i, ψ (x j)))
      (moved N K ψ (singleShift i d)) := by
  apply (move_hasSum hk hk1 hp hs (singleShift i d)).congr_fun
  intro x
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [singleShift, ite_true]
  congr 2
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem shiftSum_eq (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hp : ∀ i, 0 ≤ ψ i) (hs : Summable ψ) (d : ℤ) :
    shiftSum N K ψ d =
      ∑ i, (moved N K ψ (singleShift i d) + moved N K ψ (singleShift i (-d))) := by
  have h := hasSum_sum (s:=univ) (fun i _ =>
    (single_hasSum hk hk1 hp hs i d).add (single_hasSum hk hk1 hp hs i (-d)))
  simpa only [shiftSum, sub_neg_eq_add, add_mul, mul_add, mul_sum] using h.tsum_eq

def digit : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

def five (a b c : ℝ) : Fin 5 → ℝ := ![a, b, b, c, c]

def weight (j : ℕ) : Fin 5 → ℝ :=
  five (middleCount j true / (2:ℝ)^24) (leftCount j true / (2:ℝ)^24) (rightCount j true / (2:ℝ)^24)

private theorem five_sum (a b c : ℝ) : ∑ i, five a b c i = a + 2*b + 2*c := by
  simp [five, Fin.sum_univ_succ]
  ring

private theorem five_action (a b c : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    ψ k * a + (ψ (k-1) + ψ (k+1))*b + (ψ (k-2)+ψ (k+2))*c =
      ∑ t, five a b c t * ψ (k - digit t) := by
  simp [five, digit, Fin.sum_univ_succ]
  ring

theorem weight_nc (j : ℕ) (i : Fin 5) : 0 ≤ weight j i := by
  have pos (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      ∀ t, 0 ≤ five a b c t := by
    intro t
    match t with
    | 0 => exact ha
    | 1 | 2 => exact hb
    | 3 | 4 => exact hc
  exact pos _ _ _ (by positivity) (by positivity) (by positivity) i

theorem weight_sum (j : ℕ) (hj : j < 10) : ∑ i, weight j i = 1 := by
  have count : ∀ k : Fin 10, middleCount k true + 2*leftCount k true + 2*rightCount k true =
      2^24 := by decide +kernel
  have he : (middleCount j true : ℝ) + 2*leftCount j true + 2*rightCount j true = 2^24 := by
    exact_mod_cast count ⟨j,hj⟩
  rw [weight, five_sum]
  linarith only [he]

theorem shifted_sum (ψ : ℤ → ℝ) (j : ℕ) (k : ℤ) :
    shifted ψ j true k = ∑ t, weight j t * ψ (k - digit t) := by
  exact five_action _ _ _ ψ k

theorem shifted_eq (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hp : ∀ i, 0 ≤ ψ i) (hs : Summable ψ) (j : ℕ) :
    prob N K (shifted ψ j true) =
      ∑ a : Fin N → Fin 5, (∏ i, weight j (a i)) * moved N K ψ (fun i => digit (a i)) := by
  have h := hasSum_sum (s:=univ) (fun (a : Fin N → Fin 5) _ =>
    (move_hasSum hk hk1 hp hs (fun i => digit (a i))).mul_left (∏ i, weight j (a i)))
  refine Eq.trans ?_ h.tsum_eq
  apply tsum_congr
  intro x
  simp_rw [shifted_sum]
  rw [Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib]
  ring
end
end Frodo.Security.Gaussian
