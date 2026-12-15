import Selector.ExplicitAverage
import Selector.ExplicitROM
import Selector.ExplicitTotal

/-! The classical multi-user experiment uses one bit and two independent
uniform tables. Its public simulation agrees with the existing lazy
random-oracle game on the attack compiled without decapsulation queries. -/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp DeferredSampling UCCAAverage
open private guess from Selector.ExplicitAverage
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

/-- The output is the win bit. Use `false` for explicit rejection under
the secret key and `true` for simulation from the public log. -/
def experiment (P : STU.Base PK SK C M R) (cap : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (sim : Bool) : ProbComp Bool := do
  let ks ← STEventTrace.keys P.keygen u
  let b ← uniform Bool
  let f ← uniform ((PK × M) × C × S → K)
  let g ← uniform (PK × M × S → R)
  let r ← fixed P ks b sim (fun pm s => g (pm.1,pm.2,s)) (fun pm ct => f (pm,ct))
    (A (Extract.pub ks)) [] (Hist.empty (limit:=cap))
  return r == b

theorem experiment_total (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap : ℕ) (A : Theorem8.Attack u PK M S C R K) (sim : Bool) (legal : Legal cap A) :
    probFailure (experiment P cap A sim) = 0 := by
  unfold experiment
  apply ProbCompLaws.total_bind _ _ (UTwoKeys.keys_total _ total u)
  intro ks
  refine ProbCompLaws.total_bind _ _ (by simp [uniform]) (fun b => ?_)
  refine ProbCompLaws.total_bind _ _ (by simp [uniform]) (fun f => ?_)
  refine ProbCompLaws.total_bind _ _ (by simp [uniform]) (fun g => ?_)
  apply ProbCompLaws.total_bind _ _ (fixed_total P ks b sim _ _ legal)
  simp

private theorem output_mean (P : STU.Base PK SK C M R) (cap : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (sim x : Bool) :
    (probOutput (experiment P cap A sim) x).toReal =
      expect (STEventTrace.keys P.keygen u) (fun ks => mean fun b : Bool =>
        mean fun f : (PK × M) × C × S → K => mean fun g : PK × M × S → R =>
          (probOutput (fixed P ks b sim (fun pm s => g (pm.1,pm.2,s)) (fun pm ct => f (pm,ct))
            (A (Extract.pub ks)) [] (Hist.empty (limit:=cap))) (if x then b else !b)).toReal) := by
  rw [experiment,bind_mass]
  simp only [uniform_mass, guess]

theorem experiment_mean (P : STU.Base PK SK C M R) (cap : ℕ)
    (A : Theorem8.Attack u PK M S C R K) (sim : Bool) :
    (probOutput (experiment P cap A sim) true).toReal =
      expect (STEventTrace.keys P.keygen u) (fun ks => mean fun b : Bool =>
        mean fun f : (PK × M) × C × S → K => mean fun g : PK × M × S → R =>
          (probOutput (fixed P ks b sim (fun pm s => g (pm.1,pm.2,s)) (fun pm ct => f (pm,ct))
            (A (Extract.pub ks)) [] (Hist.empty (limit:=cap))) b).toReal) :=
  output_mean P cap A sim true

/-- This equality also preserves the probability of aborting. -/
theorem passive_eq (P : STU.Base PK SK C M R) (cap : ℕ)
    (A : Theorem8.Attack u PK M S C R K) :
    evalDist (experiment P cap A true) =
      evalDist (runROM (indCCA (Theorem8.kem P) u cap (passive P.enc A))) := by
  apply OptionT.ext
  apply evalDist_ext_probEvent
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' probOutput_ne_top probOutput_ne_top).mp
  rw [output_mean]
  exact (average_indCCA P (passive P.enc A) cap
    (fun ks b g f => fixed P ks b true g f (A (Extract.pub ks)) [] (Hist.empty (limit:=cap)))
    (fun ks b g f z => compiled_view P ks b g f A cap z) x).symm

theorem passive_total (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap : ℕ) (A : Theorem8.Attack u PK M S C R K) (legal : Legal cap A) :
    probFailure (runROM (indCCA (Theorem8.kem P) u cap (passive P.enc A))) = 0 := by
  have eq := experiment_total P total cap A true legal
  rw [probFailure_def, passive_eq] at eq
  exact eq

end
end Frodo.Security.GHS.ClassicalExplicit
