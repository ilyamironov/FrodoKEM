import Selector.ClassicalCCA

/-! An attack with no dependence on fallback secrets can be evaluated
using only the base key distribution. The two tables are independent,
and the coin table is averaged last so that a query can be resampled.
Both output probabilities are preserved, including for partial games. -/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp DeferredSampling UCCAAverage UKeySeparation UChallengeGame
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

variable {PK SK C M S R K : Type} {u : ℕ}
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]
  [SelectableType K] [SelectableType R]
  [∀ j, SelectableType ((STU.Oracles (PK × M) S C R K).range j)]

private theorem evaluated_keys (P : STU.Base PK SK C M R)
    (g : PK × M → S → R) (f : PK × M → C × S → K) (n : ℕ) :
    STU.evaluate g f (drawKeys (Theorem8.kem P).keygen n) =
      STEventTrace.keys (keyDraw (tagged P)) n := by
  induction n with
  | zero => simp only [drawKeys,STEventTrace.keys,STU.eval_pure]
  | succ n ih =>
    rw [drawKeys, STEventTrace.keys]
    simp only [STU.eval_bind, STU.eval_pure, ih]
    simp only [Theorem8.kem, STU.eval_bind, STU.eval_pure, STU.eval_coin, keyDraw, tagged]

private theorem guess (p : ProbComp Bool) (b x : Bool) :
    probOutput (p >>= fun r => pure (r == b)) x = probOutput p (if x then b else !b) := by
  rw [probOutput_bind_eq_sum_fintype, Fintype.sum_bool]
  cases x <;> cases b <;> simp

private theorem fixed_average (P : STU.Base PK SK C M R)
    (A : Theorem8.Attack u PK M S C R K) (cap : ℕ)
    (g : PK × M → S → R) (f : PK × M → C × S → K)
    (D : (Fin u → PK × SK) → Bool → ProbComp Bool)
    (same : ∀ ks b (z : Fin u → M), (STU.evaluate g f
      (play (ccaHandler (Theorem8.kem P) (Extract.extend ks z) b)
        (A (Extract.pub ks)) (Hist.empty (limit:=cap))) >>= fun x => pure x.1) = D ks b)
    (x : Bool) :
    (probOutput (STU.evaluate g f (indCCA (Theorem8.kem P) u cap A)) x).toReal =
      expect (STEventTrace.keys P.keygen u) (fun ks =>
        mean fun b => (probOutput (D ks b) (if x then b else !b)).toReal) := by
  simp only [indCCA, indCCAFixed, STU.eval_bind, STU.eval_pure, evaluated_keys]
  conv_lhs =>
    arg 1; arg 1; arg 1
    rw [STU.evaluate,unif_forward]
  rw [uniform_mass, ← mean_expect]
  apply congrArg mean
  funext b
  rw [bind_mass, Extract.key_average]
  apply congrArg (expect (STEventTrace.keys P.keygen u))
  funext ks
  conv_rhs => rw [← mean_const (X := Fin u → M)
    (probOutput (D ks b) (if x then b else !b)).toReal]
  apply congrArg mean
  funext z
  rw [← guess, ← same ks b z, bind_assoc]
  simp only [pure_bind]
  rfl

private theorem average_tables {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (d : ProbComp Z) (q : X → Y → Z → Bool → ℝ) :
    mean (fun g : X => mean fun f : Y => expect d (fun ks => mean (q g f ks))) =
      expect d (fun ks => mean fun b => mean fun f => mean fun g => q g f ks b) := by
  simp only [mean_expect]
  apply congrArg (expect d)
  funext ks
  rw [mean_comm]
  conv_rhs => rw [mean_comm]
  apply congrArg mean
  funext f
  rw [mean_comm]

/-- Average a fixed-table characterization of the attack. Its view must be
independent of the fallback vector, which holds for passive attacks.
Choosing x = true gives the win probability, x = false the loss probability. -/
theorem average_indCCA (P : STU.Base PK SK C M R)
    (A : Theorem8.Attack u PK M S C R K) (cap : ℕ)
    (D : (Fin u → PK × SK) → Bool → (PK × M → S → R) →
      (PK × M → C × S → K) → ProbComp Bool)
    (same : ∀ ks b g f (z : Fin u → M), (STU.evaluate g f
      (play (ccaHandler (Theorem8.kem P) (Extract.extend ks z) b)
        (A (Extract.pub ks)) (Hist.empty (limit:=cap))) >>= fun x => pure x.1) = D ks b g f)
    (x : Bool) :
    (probOutput (runROM (indCCA (Theorem8.kem P) u cap A)) x).toReal =
      expect (STEventTrace.keys P.keygen u) (fun ks => mean fun b : Bool =>
        mean fun f : (PK × M) × C × S → K => mean fun g : PK × M × S → R =>
          (probOutput (D ks b (fun pm s => g (pm.1,pm.2,s)) (fun pm ct => f (pm,ct)))
            (if x then b else !b)).toReal) := by
  rw [UJointGame.averageG]
  let e := (Equiv.prodAssoc PK M S).symm.arrowCongr (Equiv.refl R)
  rw [← mean_reindex e]
  rw [← average_tables]
  apply congrArg mean
  funext g
  rw [MixedROM.runROM_as_mean]
  apply congrArg mean
  funext f
  rw [fixed_fixG]
  exact fixed_average P A cap (fun pm s => g (pm.1,pm.2,s)) (fun pm ct => f (pm,ct))
    (fun ks b => D ks b _ _) (fun ks b z => same ks b _ _ z) x

end
end Frodo.Security.GHS.ClassicalExplicit
