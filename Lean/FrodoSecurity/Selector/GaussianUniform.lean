import Selector.GaussianCCA
import Selector.GaussianGenerator
import Selector.GaussianNormal

/-! # A standard one-column hypothesis for an ideal matrix table
The test receives one uniform public matrix and one response. Its
additional simulated inputs and coins are averaged inside the test.
The hardness estimate at the cost of this test is an explicit premise. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives Bytes)
open Frodo.Algebraic (Mat)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

abbrev GaussianTable (p : Profile) := Bytes 16 → Mat p.d p.n p.n

/-- A public test on a single ordinary matrix and response. -/
def uniformGaussianTest (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (base : GaussianTable p → Primitives)
    (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x))) (j d c : ℕ) :=
  Gaussian.test (Gaussian.column (D:=p.d) (n:=p.n) id)
    (Gaussian.plantMatrix (GaussianTests p level variant u cap q b hu base A budget))
    j d (c/2^21)

theorem uniformGaussianTest_bounds (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (u cap q b : ℕ) [NeZero u] (hu : u = 2^32)
    (base : GaussianTable p → Primitives) (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x))) (j d c : ℕ) (hj : j < 10)
    (hc : c ≤ 110) :
    ∀ M y, let t := uniformGaussianTest p level variant u cap q b hu base A budget j d c M y
           0 ≤ t ∧ t ≤ 1 := by
  have hn : p.n = 640 := by simp [Profile.n,level]
  intro M y
  refine Gaussian.test_bounds _ _ ?_ hj _ ?_ ?_ M y
  · refine Gaussian.plantMatrix_bounds (GaussianTests p level variant u cap q b hu base A budget) ?_
    intro ws z
    exact Gaussian.seedTest_bounds
      (gaussRule p level variant u cap q b hu base A budget (gaussRows p u cap base A) ws.1)
      (gaussDesign p base ws.1) (wordLaw p) ws.2 z
  · rw [hn]
    have h : (c:ℝ) ≤ 110 := by exact_mod_cast hc
    linarith only [h]
  · positivity

/-- The Gaussian challenge is A s + e in the usual positive-secret convention. -/
def uniformGaussianGap (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (base : GaussianTable p → Primitives)
    (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x))) (j d c : ℕ) : ℝ :=
  Gaussian.decisionGap Gaussian.normalColumn
    (uniformGaussianTest p level variant u cap q b hu base A budget j d c) Gaussian.bin

/-- Either certified translation on a single conventional DLWE column.
The per-test gap is arbitrary and already includes all simulation costs. -/
theorem cca_gaussian640_profile (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : GaussianTable p → Primitives)
    (realizes : ∀ w s, (Frodo.AlgebraicIetf.ops p (base w)).gen s = w s)
    (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : gaussGame p u cap base A none = 0) (hb : b ≤ 2^96+3*2^64)
    {d c : ℕ} {B l e : ℝ} (hp : Gaussian.profile d c B l) (he : 0 ≤ e)
    (hard : ∀ j : ℕ, j < 10 →
      uniformGaussianGap p level variant u cap q b hu base A budget j d c ≤ e) :
    GaussianConclusion p u cap base A ok
      (7/2^65 + 1/2^126 + Gaussian.factor B l e / 2^(74.352:ℝ)) := by
  have gaps : Gaussian.JointGaps
      (gaussRule p level variant u cap q b hu base A budget (gaussRows p u cap base A))
      (gaussDesign p base) (gaussGen p base) (wordLaw p) d c e := by
    rw [show gaussGen p base = id by funext w s; exact realizes w s]
    refine (Gaussian.joint_ideal (wordLaw p) _ _ d c e).mpr ?_
    intro j hj
    rw [Gaussian.normal_gap]
    exact hard j hj
  exact cca_gaussian640 p level variant u cap q b hu hc hq base A budget hf hd ok hb hp he gaps

/-- The same CPA test works for both translations. The two gap
bounds may differ, for example because the simulations cost different
amounts. Taking the minimum spends no additional advantage. -/
theorem cca_gaussian640_best (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : GaussianTable p → Primitives)
    (realizes : ∀ w s, (Frodo.AlgebraicIetf.ops p (base w)).gen s = w s)
    (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : gaussGame p u cap base A none = 0) (hb : b ≤ 2^96+3*2^64)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (left : ∀ j : ℕ, j < 10 →
      uniformGaussianGap p level variant u cap q b hu base A budget j 11 110 ≤ x)
    (right : ∀ j : ℕ, j < 10 →
      uniformGaussianGap p level variant u cap q b hu base A budget j 13 49 ≤ y) :
    GaussianConclusion p u cap base A ok
      (7/2^65 + 1/2^126 +
        min (Gaussian.factor 1 0.135 x) (Gaussian.factor 1.72 0.06 y) / 2^(74.352:ℝ)) := by
  rcases le_total (Gaussian.factor 1 0.135 x) (Gaussian.factor 1.72 0.06 y) with h | h
  · rw [min_eq_left h]
    exact cca_gaussian640_profile p level variant u cap q b hu hc hq base realizes A budget hf hd ok hb
      (d:=11) (c:=110) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) hx left
  · rw [min_eq_right h]
    exact cca_gaussian640_profile p level variant u cap q b hu hc hq base realizes A budget hf hd ok hb
      (d:=13) (c:=49) (Or.inr ⟨rfl,rfl,rfl,rfl⟩) hy right

theorem cca_gaussian640_uniform (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : GaussianTable p → Primitives)
    (realizes : ∀ w s, (Frodo.AlgebraicIetf.ops p (base w)).gen s = w s)
    (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : gaussGame p u cap base A none = 0) (hb : b ≤ 2^96+3*2^64)
    (T : ℝ) (ht : 0 ≤ T) (hT : T ≤ 2^129)
    (hard : ∀ j : ℕ, j < 10 →
      uniformGaussianGap p level variant u cap q b hu base A budget j 13 49 ≤ Gaussian.adjustedGap T) :
    GaussianConclusion p u cap base A ok (Gaussian.loss640 T) := by
  have he := Gaussian.adjustedGap_nonneg ht
  have hp : Gaussian.profile 13 49 1.72 0.06 := Or.inr ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨legal,h⟩ := cca_gaussian640_profile p level variant u cap q b hu hc hq base realizes A budget hf hd ok hb hp he hard
  exact ⟨legal,h.trans_le (add_le_add le_rfl (Gaussian.budget640 ht hT).le)⟩

/-- Instantiate the IETF ideal generator and use just T / 2^149.8 on the
ordinary uniform-matrix tests. No AES permutation claim is used here. -/
theorem cca_gaussian640_ideal (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (bg : Primitives) (A : GaussianTable p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
    (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
    (ok : gaussGame p u cap (generatorPrimitives p bg) A none = 0) (hb : b ≤ 2^96+3*2^64)
    (T : ℝ) (ht : 0 ≤ T) (hT : T ≤ 2^129)
    (hard : ∀ j : ℕ, j < 10 →
      uniformGaussianGap p level variant u cap q b hu (generatorPrimitives p bg) A budget j 13 49 ≤
        T / 2^(149.8:ℝ)) :
    GaussianConclusion p u cap (generatorPrimitives p bg) A ok (Gaussian.loss640 T) :=
  cca_gaussian640_uniform p level variant u cap q b hu hc hq _ (generatorPrimitives_gen p bg)
    A budget hf hd ok hb T ht hT (fun j hj => (hard j hj).trans (Gaussian.adjustedGap_ge ht))
end
end Frodo.Security.Figure5Matching
