import Selector.ExplicitExperiment
import Selector.ExplicitSelection
import Selector.ExplicitStep

/-!
# From a fixed-key comparison to classical explicit-rejection security

The public query weights are averaged over the simulated transcript.
A list containing two identical public keys is charged at most once in
the comparison between real and simulated decapsulation.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp DeferredSampling UCCAAverage USimulation
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

private theorem gap {X : Type} [Fintype X] (f g : X → ℝ) :
    |mean f - mean g| ≤ mean (fun x => |f x - g x|) := by
  rw [mean_sub]
  exact abs_mean_le _

private theorem law_gap {X : Type} [Fintype X] (p : ProbComp X) (f g : X → ℝ) :
    |expect p f - expect p g| ≤ expect p (fun x => |f x - g x|) := by
  have h := expect_abs p (fun x => f x - g x)
  simpa only [expect,mul_sub,Finset.sum_sub_distrib] using h

private theorem scale {X : Type} [Fintype X] (p : ProbComp X) (f : X → ℝ) (c : ℝ) :
    expect p (fun x => c * f x) = c * expect p f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {PK SK C M S R K : Type} {u : ℕ} [NeZero u]
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]
  [SelectableType K] [SelectableType R]
  [∀ j, SelectableType ((STU.Oracles (PK × M) S C R K).range j)]

/-- Charge a failure only to the user addressed by a public G call.
A valid decapsulation missed by the simulator is covered by the spread term. -/
theorem bridge (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap g d : ℕ) (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ pk, Within UQueryExtraction.gCost (A pk) g)
    (legal : Legal cap A) (ε : ℝ) (pos : 0 ≤ ε)
    (hop : ∀ ks : Fin u → PK × SK, Function.Injective (fun i => (ks i).1) →
      ∀ (b : Bool) (f : PK × M → C × S → K),
      (mean fun G : PK × M × S → R =>
        |(probOutput (fixed P ks b false (fun pm s => G (pm.1,pm.2,s)) f
            (A (fun i => (ks i).1)) [] (Hist.empty (limit:=cap))) b).toReal -
         (probOutput (fixed P ks b true (fun pm s => G (pm.1,pm.2,s)) f
            (A (fun i => (ks i).1)) [] (Hist.empty (limit:=cap))) b).toReal|) ≤
      (mean fun G : PK × M × S → R => ∑ i, visits P.enc (fun j => (ks j).1) b
        (fun pm s => G (pm.1,pm.2,s)) f (A (fun i => (ks i).1)) []
          (Hist.empty (limit:=cap)) i * GHS5.singleWorst P (ks i)) + (d:ℝ) * ε) :
    advantage (experiment P cap A false) (experiment_total P total cap A false legal) ≤
      advantage (runROM (indCCA (Theorem8.kem P) u cap (passive P.enc A)))
        (passive_total P total cap A legal) +
      ((g:ℝ) * selectionError P cap g A + (d:ℝ) * ε + Theorem8.keyCollision P u) := by
  unfold advantage
  rw [← probOutput_congr (x:=true) rfl (passive_eq P cap A), add_comm, ← sub_le_iff_le_add]
  refine le_trans (abs_sub_abs_le_abs_sub _ _) ?_
  rw [sub_sub_sub_cancel_right,experiment_mean,experiment_mean]
  refine le_trans (law_gap _ _ _) ?_
  rw [Theorem8.keyCollision, ← Extract.expect_collision, selectionError, ← scale,
    ← expect_const _ (UTwoKeys.keys_total P.keygen total u) ((d:ℝ) * ε), ← Extract.expect_add,
    ← Extract.expect_add]
  apply UCandidateAverage.expect_le
  intro ks
  refine le_trans (gap _ _) ?_
  by_cases inj : Function.Injective (Extract.pub ks)
  · rw [ite_eq_left inj,add_zero]
    change _ ≤ (g:ℝ) * ∑ i, selection P.enc cap g A (fun j => (ks j).1) i *
      GHS5.singleWorst P (ks i) + (d:ℝ) * ε
    rw [← weighted_selection P cap g A hg ks inj, ← mean_add_const]
    apply mean_le
    intro b
    rw [← mean_add_const]
    refine le_trans (gap _ _) (mean_le _ _ ?_)
    intro f
    exact (gap _ _).trans (hop ks inj b (fun pm ct => f (pm,ct)))
  · rw [ite_eq_right inj]
    have zero : ∀ i, selection P.enc cap g A (fun j => (ks j).1) i = 0 :=
      fun _ => ite_eq_right inj
    simp only [zero,zero_mul,Finset.sum_const_zero,mul_zero,zero_add]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) pos))
    apply mean_bound
    intro b
    refine le_trans (gap _ _) (mean_bound ?_)
    intro f
    refine le_trans (gap _ _) (mean_bound ?_)
    intro G
    exact output_unit _ _ _

end
end Frodo.Security.GHS.ClassicalExplicit
