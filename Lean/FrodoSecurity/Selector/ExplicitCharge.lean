import Selector.ClassicalCCA

/-!
# Averaging over unobserved G entries

The argument compares probabilities of the same output under two interpreters.
A public G request can pay for an incorrectly decrypted record. An issued
challenge fixes its row without a correctness charge. A decapsulation can
guess an unobserved row, but the simulator never reads it.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec DeferredSampling UCCAAverage USimulation
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8000

variable {PK SK C M S R K : Type} {u cap : ℕ}
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling
open private GHS5.badCoins GHS5.badCoins_le GHS5.owner from SecurityProofs.Quantum.GHS5.Rate

variable {X Y I : Type} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq X]

def fill (L : List X) (T G : X → Y) (a : X) := if a ∈ L then T a else G a
def value (L : List X) (T : X → Y) (a : X) (r : Y) := if a ∈ L then T a else r

theorem fill_row (L : List X) (T : X → Y) (a : X) (r : Y) (G : X → Y) :
    fill L T (Function.update G a r) a = value L T a r := by simp [fill,value]

theorem fill_step (L : List X) (T : X → Y) (a : X) (r : Y) (G : X → Y) :
    fill L T (Function.update G a r) =
      fill (a::L) (Function.update T a (value L T a r)) G := by
  funext x
  by_cases e : x = a
  · subst x; simp [fill,value]
  · simp [fill,e,Function.update_of_ne]

theorem mean_row (a : X) (f : (X → Y) → ℝ) :
    mean f = mean (fun r => mean (fun G => f (Function.update G a r))) :=
  DeferredSampling.resample a (fun T _ => f T)

theorem mean_row_le (a : X) (p : (X → Y) → ℝ) (z : ℝ)
    (next : ∀ r : Y, mean (fun G => p (Function.update G a r)) ≤ z) : mean p ≤ z := by
  rw [mean_row a p]
  exact (mean_le _ _ next).trans_eq (mean_const z)

theorem mean_bound {X : Type} [Fintype X] [Nonempty X] {v : X → ℝ} {c : ℝ}
    (h : ∀ x, v x ≤ c) : mean v ≤ c := (mean_le _ _ h).trans_eq (mean_const c)

/-- Only the rows in a failure set need the trivial probability bound. -/
theorem mean_bad (a : X) (p : (X → Y) → ℝ) (bad : Finset Y)
    {z cost : ℝ} (hz : 0 ≤ z) (hbad : (bad.card : ℝ) / Fintype.card Y ≤ cost)
    (unit : ∀ G, p G ≤ 1)
    (next : ∀ r ∉ bad, mean (fun G => p (Function.update G a r)) ≤ z) :
    mean p ≤ cost + z := by
  rw [mean_row a p]
  have fee : mean (fun r => if r ∈ bad then (1:ℝ) else 0) ≤ cost := by
    simpa [mean,Finset.sum_boole] using hbad
  refine le_trans ?_ (add_le_add fee (mean_const (X:=Y) z).le)
  rw [← mean_add_pointwise]
  apply mean_le
  intro r
  by_cases h : r ∈ bad
  · rw [ite_eq_left h]
    exact (mean_bound (fun _ => unit _)).trans (le_add_of_nonneg_right hz)
  · rw [ite_eq_right h,zero_add]
    exact next r h

theorem output_unit {α : Type} (p q : ProbComp α) (x : α) :
    |(probOutput p x).toReal - (probOutput q x).toReal| ≤ 1 := by
  have h (d : ProbComp α) : (probOutput d x).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h p),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (h q)⟩

/-- A single query pays the error of its owner, or zero for an external key. -/
theorem address_fee (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    (inj : Function.Injective (fun i => (ks i).1)) (a : PK × M × S) :
    ((GHS5.failureSet P (fun i => (ks i).1) (fun i => (ks i).2) a).card : ℝ) /
      Fintype.card R ≤ ∑ i, (if (ks i).1 = a.1 then 1 else 0) * GHS5.singleWorst P (ks i) := by
  by_cases addressed : ∃ i, (ks i).1 = a.1
  · obtain ⟨i,hi⟩ := addressed
    have sub : GHS5.failureSet P (fun i => (ks i).1) (fun i => (ks i).2) a ⊆
        GHS5.badCoins P (ks i) a.2.1 := by
      intro y mem
      obtain ⟨j,hj,bad⟩ := GHS5.owner P ks a mem
      rwa [show i = j from inj (hi.trans hj.symm)]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
      (by positivity)).trans ((GHS5.badCoins_le P (ks i) a.2.1).trans ?_)
    apply le_trans _ (Finset.single_le_sum (f := fun j =>
      (if (ks j).1 = a.1 then (1:ℝ) else 0) * GHS5.singleWorst P (ks j))
      (fun j _ => mul_nonneg (by split <;> norm_num) ENNReal.toReal_nonneg) (Finset.mem_univ i))
    simp [hi]
  · have empty : GHS5.failureSet P (fun i => (ks i).1) (fun i => (ks i).2) a = ∅ := by
      ext y
      simp only [GHS5.failureSet,Finset.mem_filter,Finset.notMem_empty,iff_false]
      rintro ⟨_,i,hi,_⟩
      exact addressed ⟨i,hi⟩
    rw [empty,Finset.card_empty,Nat.cast_zero,zero_div]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (by split <;> norm_num) ENNReal.toReal_nonneg)

end
end Frodo.Security.GHS.ClassicalExplicit
