import ClassicalCompact
import ClassicalDLWE

/-! The page-7 comparisons, on the joint Figure 5 game. Worst-user inputs
refer to actual shared-table failure rates, not to a particular adversary.
No matrix hardness assumption is needed in the statistical comparison. -/
namespace Frodo.Security.Figure5Matching
open Frodo Figure5Profile Figure5Expansion DeferredSampling
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open Figure5MixtureSecurity (advantage)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives Bytes)
open GHS25.Selector.Seed (IsSelection E E_mono E_nonneg E_const E_sum select_le)
open private two_entries from Selector.FigureNoiseBase
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

private theorem mean_le_of_instances {X : Type} {i j : Fintype X} (f g : X → ℝ)
    (h : ∀ x, f x ≤ g x) : @mean X i f ≤ @mean X j g := by
  cases Subsingleton.elim i j
  exact mean_le _ _ h

private theorem path_valid {I R V : Type} {u b e : ℕ} {f : (I ⊕ R → V) → Fin u → ℝ}
    (mix : GHS25.Selector.ClassicalAccess.Mix b e f) (T : I ⊕ R → V) : IsSelection (f T) := by
  obtain ⟨Ω, inst, μ, path, same⟩ := mix
  constructor
  · intro i
    rw [← same T i]
    exact E_nonneg _ fun w => ((path w).valid _ _).nonneg i
  · simp_rw [← same T]
    rw [← E_sum]
    exact (E_mono μ fun w => ((path w).valid _ _).total).trans_eq (E_const μ 1)

/-- Empirical worst user after sampling all key labels with replacement. -/
def classicalWorst (p : Profile) (u : ℕ) [NeZero u] : ℝ :=
  mean fun T : RawTable p => mean fun k : Fin u → Seed p =>
    Finset.univ.sup' Finset.univ_nonempty (fun i =>
      mean fun r : Seed p => bufferBad p (T (.inl (k i))) (T (.inr r)))

/-- For a single key the two addresses are distinct by tag, even for equal labels. -/
theorem classicalWorst_one (p : Profile) : classicalWorst p 1 ≤ table4 p := by
  unfold classicalWorst
  rw [mean_comm]
  refine le_trans ?_ (mean_const (X:=Fin 1 → Seed p) (table4 p)).le
  apply mean_le
  intro k
  have one (f : Fin 1 → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = f 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => (congrArg f (Subsingleton.elim i 0)).le
    · exact Finset.le_sup' f (Finset.mem_univ 0)
  simp only [one]
  rw [mean_comm]
  refine le_trans ?_ (mean_const (X:=Seed p) (table4 p)).le
  exact mean_le _ _ fun r => (two_entries (.inl (k 0) : Seed p ⊕ Seed p) (.inr r)
    (by simp) (bufferBad p)).trans_le (bufferRate_lt p).le

variable {W : Type} [Fintype W] [Nonempty W] {p : Profile} {u b : ℕ} [NeZero u]

/-- Even a selector which knows the realized table cannot exceed its maximum. -/
theorem weighted_worst (cap q : ℕ) (hq : 0 < q) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
    (tape : Finset Bits) :
    Figure5MixtureSecurity.mean (jointSetup W p) (fun t =>
      weighted (pke p (model p (matrixFamily p (base t.1)) t.2)) (wire p) u cap (A t) tape) ≤
      (q:ℝ) * classicalWorst p u := by
  rw [jointSetup_mean]
  refine le_trans ?_ (mean_const (X:=W) _).le
  apply mean_le
  intro w
  rw [setup_mean]
  refine le_trans ?_ (mean_const (X:=SeedMap) _).le
  apply mean_le
  intro h
  let fam := matrixFamily p (base w)
  refine (weighted_table p (fam h) u cap q hq (fun T => A (w,h,T)) tape).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  unfold tableScore classicalWorst
  refine mean_le_of_instances _ _ ?_
  intro T
  refine mean_le_of_instances _ _ ?_
  intro k
  let rate := fun i => mean fun r : Seed p => bufferBad p (T (.inl (k i))) (T (.inr r))
  have each (i : Fin u) : rate i ≤ Finset.univ.sup' Finset.univ_nonempty rate :=
    Finset.le_sup' rate (Finset.mem_univ i)
  have nn : 0 ≤ rate 0 := by
    refine (mean_const (X:=Seed p) 0).symm.trans_le (mean_le _ _ ?_)
    intro r
    unfold bufferBad
    split <;> norm_num
  refine le_trans ?_ (mean_const (X:=Fin u → Bytes 16) _).le
  apply mean_le
  intro z
  exact select_le (path_valid (weight_budget (family:=fam) (cap:=cap) (tape:=tape)
    (budget w) h (fun j => displayed p (fam h) (z j) (T (.inl (k j))))) T) (nn.trans (each 0)) each

/-- A fixed CPA test for both columns. The only existential is its legality proof. -/
def classicalResult (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (ok : gaussGame p u cap base A none = 0) (x : ℝ) : Prop :=
  let family := fun w => matrixFamily p (base w)
  let B := fun t : W × Setup p =>
    profileTest p u cap (family t.1) (fun s => A (t.1,s)) (gaussRows p u cap base A) t.2
  let E := fun t : W × Setup p => pke p (model p (family t.1) t.2)
  ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
    advantage (gaussGame p u cap base A) ok ≤
      advantage (sharedCPA (jointSetup W p) E u cap B) legal + (2 : ℝ)^(-x)

/-- Statistical rows, also for a fixed generator (take W = Unit). -/
theorem classicalCCA_statistical (std : p.variant = .standard) (cap : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u (2^64) b (fun x => A (w,x)))
    (hf : ∀ x pp, Within publicF (A x pp) (2^64)) (hd : ∀ x pp, Within decapsCost (A x pp) (2^64))
    (ok : gaussGame p u cap base A none = 0) {f x : ℝ}
    (cell : ClassicalTable.Cell (8*p.secBytes) u cap f x)
    (worst : classicalWorst p u ≤ (2:ℝ)^(-f)) : classicalResult p u cap base A ok x := by
  apply cca_joint_compact_cell p std u cap base A (fun z => (budget z.1).within z.2) hf hd ok cell
  have w := weighted_worst cap (2^64) (by positivity) base A budget (gaussRows p u cap base A)
  rw [Nat.cast_pow, Nat.cast_ofNat] at w
  exact w.trans (mul_le_mul_of_nonneg_left worst (by positivity))

/-- Public-choice rows, under the paper's threshold on the *induced* normal-form
column distinguisher. `price` is solely an inequality on the numerical inputs. -/
theorem classicalCCA_nfDLWE (std : p.variant = .standard) (hu : u = 2^32)
    (bg : Primitives) (A : MatrixOracle p × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u (2^64) b (fun z => A (w,z)))
    (hf : ∀ z pp, Within publicF (A z pp) (2^64)) (hd : ∀ z pp, Within decapsCost (A z pp) (2^64))
    (ok : gaussGame p u (2^64) (generatorPrimitives p bg) A none = 0)
    (fit : Fin u ↪ Seed p) {grid : ℕ} (F : FrequencyData p u grid) {f x : ℝ}
    (cell : ClassicalTable.Cell (8*p.secBytes) u (2^64) f x)
    (price : 2*(F.estimate p.n).delta + transferCost p u (2^64) (2^64) b ≤ (2:ℝ)^(-f))
    (hard : classicalGap bg A budget fit (gaussRows p u (2^64) (generatorPrimitives p bg) A) F
      (2^64) ≤ 1/2^33) : classicalResult p u (2^64) (generatorPrimitives p bg) A ok x := by
  let base := generatorPrimitives p bg
  let tape := gaussRows p u (2^64) base A
  apply cca_joint_compact_cell p std u (2^64) base A (fun z => (budget z.1).within z.2) hf hd ok cell
  have w := weighted_nfDLWE bg A budget fit tape F (2^64) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at w
  refine w.trans (mul_le_mul_of_nonneg_left (le_trans ?_ price) (by positivity))
  have fac : 1 + 2*(u:ℝ)*classicalGap bg A budget fit tape F (2^64) ≤ 2 := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hard (by positivity))) ?_
    rw [hu]; norm_num
  exact add_le_add (mul_le_mul_of_nonneg_right fac ((F.estimate p.n).delta_nonneg (by positivity))) le_rfl

end
end Frodo.Security.Figure5Matching
