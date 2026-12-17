import Selector.GaussianMix

/-! # One Gaussian challenge, one run of a public selector

The input to the test is a public index and a response. All shifts are
chosen by the test. The uniform branch is exactly balanced. -/
namespace Frodo.Security.Gaussian
open Finset GHS25.Selector.Shift GHS25.Selector.Shift.Law
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {N : ℕ} {S Y : Type} [Fintype S] [Nonempty S] [AddCommGroup Y]
    (A : S → (Fin N → ℤ) → Y) (T : S → Y → ℝ)

/-- On a fair bit return the selector's answer on a translated column or
the complement of its answer on the input column. -/
def test (j : ℕ) (d : ℤ) (h : ℝ) (s : S) (y : Y) : ℝ :=
  (mix j d h (fun v => T s (y + A s v)) + 1 - T s y) / 2

omit [Fintype S] [Nonempty S] in
theorem test_bounds (hT : ∀ s y, 0 ≤ T s y ∧ T s y ≤ 1) {j : ℕ} (hj : j < 10)
    (d : ℤ) {h : ℝ} (hn : 2*N*h ≤ 1) (hh : 0 ≤ h) (s : S) (y : Y) :
    0 ≤ test A T j d h s y ∧ test A T j d h s y ≤ 1 := by
  have lo := mix_mono j d hn hh (f:=fun _ : Fin N → ℤ => 0)
    (g:=fun v => T s (y+A s v)) (fun _ => (hT _ _).1)
  have hi := mix_mono j d hn hh (g:=fun _ : Fin N → ℤ => 1)
    (f:=fun v => T s (y+A s v)) (fun _ => (hT _ _).2)
  rw [mix_const N hj] at lo hi
  unfold test
  constructor <;> linarith only [lo,hi,(hT s y).1,(hT s y).2]

def kernel (x : Fin N → ℤ) : ℝ := (uniform S).avg fun s => T s (A s x)

omit [AddCommGroup Y] in
theorem kernel_bounds (hT : ∀ s y, 0 ≤ T s y ∧ T s y ≤ 1) (x) :
    0 ≤ kernel A T x ∧ kernel A T x ≤ 1 :=
  avg_bounds _ fun _ => hT _ _

private theorem pair {X : Type} [Fintype X] (μ : Law X) (f g : X → ℝ) :
    μ.avg (fun x => (f x + 1 - g x) / 2) = (μ.avg f + 1 - μ.avg g) / 2 := by
  simp only [div_eq_mul_inv, ← avg_mul]
  simp only [avg, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, μ.total]

private theorem real_kernel (ha : ∀ s x v, A s (x+v) = A s x + A s v)
    (j : ℕ) (d : ℤ) (h : ℝ) (x : Fin N → ℤ) :
    kernel A (test A T j d h) x =
      (mix j d h (fun v => kernel A T (x+v)) + 1 - kernel A T x) / 2 := by
  simp only [kernel,test,pair, mix_avg,ha]

variable [Fintype Y]

def decisionGap (ψ : ℤ → ℝ) : ℝ :=
  |prob N (kernel A T) ψ - (uniform S).avg (fun s => (uniform Y).avg (T s))|

theorem uniform_exact {j : ℕ} (hj : j < 10) (d : ℤ) (h : ℝ) :
    (uniform S).avg (fun s => (uniform Y).avg (test A T j d h s)) = 1/2 := by
  have aux (s : S) : (uniform Y).avg (test A T j d h s) = 1/2 := by
    have he (v : Fin N → ℤ) :
        (uniform Y).avg (fun y => T s (y + A s v)) = (uniform Y).avg (T s) := by
      simp only [avg, uniform, ← mul_sum]
      rw [show (∑ y, T s (y + A s v)) = ∑ y, T s y from Equiv.sum_comp (Equiv.addRight (A s v)) (T s)]
    unfold test
    rw [pair, mix_avg]
    simp_rw [he, mix_const N hj d h]
    ring
  simp only [aux, avg_const]

theorem gap_identity {ψ : ℤ → ℝ} (hp : ∀ k, 0 ≤ ψ k) (hs : HasSum ψ 1)
    (ha : ∀ s x v, A s (x+v) = A s x + A s v)
    (hT : ∀ s y, 0 ≤ T s y ∧ T s y ≤ 1) {j : ℕ} (hj : j < 10)
    (d : ℤ) {h : ℝ} (hn : 2*N*h ≤ 1) (hh : 0 ≤ h) :
    |(1-2*N*h) * prob N (kernel A T) (shifted ψ j true)
        + h * shiftSum N (kernel A T) ψ d - prob N (kernel A T) ψ| =
      2 * decisionGap A (test A T j d h) ψ := by
  let K := kernel A T
  let G := fun x => mix j d h (fun v => K (x+v))
  have hk (x) : 0 ≤ K x ∧ K x ≤ 1 := kernel_bounds A T hT x
  have hg (x) : 0 ≤ G x ∧ G x ≤ 1 := by
    constructor
    · exact (mix_const N hj d h 0).symm.le.trans
        (mix_mono j d hn hh fun _ => (hk _).1)
    · exact (mix_mono j d hn hh (g:=fun _ => 1) fun _ => (hk _).2).trans_eq
        (mix_const N hj d h 1)
  have hg' := (summable_prob (K:=G) (fun x => (hg x).1) (fun x => (hg x).2) hp hs.summable).hasSum
  have hk' := (summable_prob (K:=K) (fun x => (hk x).1) (fun x => (hk x).2) hp hs.summable).hasSum
  have sum : prob N (kernel A (test A T j d h)) ψ = (prob N G ψ + 1 - prob N K ψ) / 2 := by
    refine Eq.trans ?_ (((hg'.add (prod_total hp hs N)).sub hk').div_const 2).tsum_eq
    apply tsum_congr
    intro x
    rw [real_kernel A T ha]
    change (G x + 1 - K x) / 2 * _ = _
    ring
  rw [decisionGap, uniform_exact A T hj d h, sum,
      ← mix_prob (K:=K) (fun x => (hk x).1) (fun x => (hk x).2) hp hs.summable j d h]
  rw [show ((prob N G ψ + 1 - prob N K ψ) / 2 - 1 / 2) = (prob N G ψ - prob N K ψ) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
end
end Frodo.Security.Gaussian
