import Selector.ExplicitStep
import Selector.ExplicitVisits

/-! # Adaptive explicit rejection

The expectations always follow the simulation path. A decapsulation
that guesses a fresh entry is charged immediately. The induction then
continues on the simulated answer without conditioning on that guess.
In particular the same entry can be used by a future challenge.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec DeferredSampling UCCAAverage USimulation
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8000

variable {PK SK C M S R K : Type} {u cap : ℕ}
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]

local notation "Src" => Theorem8.Source u PK M S C R K

variable (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    (b : Bool) (f : PK × M → C × S → K) {ε : ℝ}

/-- The error in the simulated win probability after charging visits.
The table used for either experiment extends exactly the same prefix. -/
private def visitExcess (a : OracleComp Src Bool) (seen : List ((PK × M × S) × R))
    (h : Hist u cap (C × S)) (L : List (PK × M × S)) (T G : PK × M × S → R) : ℝ :=
  let g := fun (pm : PK × M) (s : S) => fill L T G (pm.1,pm.2,s)
  excess (fun i => GHS5.singleWorst P (ks i))
    (probOutput (fixed P ks b false g f a seen h) b).toReal
    (probOutput (fixed P ks b true g f a seen h) b).toReal
    (fun i => visits P.enc (fun j => (ks j).1) b g f a seen h i)

private theorem residual_unit (a : OracleComp Src Bool) (seen : List ((PK × M × S) × R))
    (h : Hist u cap (C × S)) (L : List (PK × M × S)) (T G : PK × M × S → R) :
    visitExcess P ks b f a seen h L T G ≤ 1 :=
  (sub_le_self _ (Finset.sum_nonneg (fun _ _ => mul_nonneg
    (visits_nonneg _ _ _ _ _ _ _ _ _) ENNReal.toReal_nonneg))).trans (output_unit _ _ _)

private theorem from_prefix (inj : Function.Injective (fun i => (ks i).1))
    (pos : 0 ≤ ε) (spread : ∀ i, GHS5.Spread P (ks i).1 ε)
    (a : OracleComp Src Bool) (d : ℕ) (budget : Within UQueryExtraction.dCost a d)
    (seen : List ((PK × M × S) × R)) (h : Hist u cap (C × S))
    (L : List (PK × M × S)) (T : PK × M × S → R) (v : Valid P ks seen h L T) :
    mean (visitExcess P ks b f a seen h L T) ≤ (d:ℝ) * ε := by
  induction a using OracleComp.inductionOn generalizing d seen h L T with
  | pure | failure =>
    apply mean_bound
    intro G
    simp only [visitExcess,excess,fixed_pure,visits_pure,fixed_failure,visits_failure,
      sub_self,abs_zero,zero_mul,Finset.sum_const_zero]
    positivity
  | query_bind j x k ih =>
    obtain ⟨cost,rest⟩ := budget
    have eq : (liftM (query (spec:=Src) j x) : OracleComp Src _) =
        OracleComp.lift (query (spec:=Src) j x) := rfl
    simp only [eq]
    rcases j with (n | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · unfold visitExcess
      dsimp only
      conv_lhs =>
        arg 1; ext G
        arg 2; rw [fixed_coin,bind_mass]
      conv_lhs =>
        arg 1; ext G
        arg 3; rw [fixed_coin,bind_mass]
      conv_lhs =>
        arg 1; ext G
        arg 4; ext i; rw [visits_coin]
      apply mix _ (probFailure_query (spec:=unifSpec) n x)
      intro y
      exact ih y d (rest y) seen h L T v
    · obtain ⟨⟨p,m⟩,s⟩ := x
      let a := (p,m,s)
      let fee := ∑ i, (if (ks i).1 = p then (1:ℝ) else 0) * GHS5.singleWorst P (ks i)
      have nonneg : 0 ≤ fee := Finset.sum_nonneg fun i _ =>
        mul_nonneg (by split <;> norm_num) ENNReal.toReal_nonneg
      have paid : ∀ r ∉ GHS5.failureSet P (fun i => (ks i).1) (fun i => (ks i).2) a,
          Valid P ks ((a,value L T a r)::seen) h (a::L)
            (Function.update T a (value L T a r)) := by
        intro r good
        apply v.read
        · intro old; simp [value,old]
        intro fresh i hi
        rw [value,ite_eq_right fresh]
        by_contra miss
        simp only [GHS5.failureSet, Finset.mem_filter] at good
        exact good ⟨Finset.mem_univ _,i,hi,miss⟩
      let cont := fun G =>
        let r := fill L T G a
        visitExcess P ks b f (k r) ((a,r)::seen) h L T G
      have bound : mean cont ≤ fee + d * ε := by
        apply mean_bad a _ _ (by positivity) (address_fee P ks inj a)
        · intro G; exact residual_unit P ks b f _ _ _ _ _ _
        intro r good
        have step := fill_step L T a r
        unfold cont visitExcess
        simp only [fill_row]
        simp_rw [step]
        exact ih _ d (rest _) _ _ _ _ (paid r good)
      have identity : ∀ G,
          cont G = fee + visitExcess P ks b f
            (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inl ()))) ((p,m),s)) >>= k)
              seen h L T G := by
        intro G
        dsimp only [cont,fee,visitExcess,a]
        conv_rhs =>
          arg 2
          rw [fixed_g,fixed_g]
          arg 4; ext j; rw [visits_g]
        simp only [excess,add_mul,Finset.sum_add_distrib]
        ring
      rw [funext identity,mean_add_pointwise,mean_const] at bound
      exact le_of_add_le_add_left bound
    · unfold visitExcess
      dsimp only
      conv_lhs =>
        arg 1; ext G
        arg 2; rw [fixed_f]
      conv_lhs =>
        arg 1; ext G
        arg 3; rw [fixed_f]
      conv_lhs =>
        arg 1; ext G
        arg 4; ext i; rw [visits_f]
      exact ih _ d (rest _) seen h L T v
    · by_cases room : (h.entries x).length < cap
      · unfold visitExcess
        dsimp only
        conv_lhs =>
          arg 1; ext G
          arg 2; rw [fixed_challenge,dite_eq_left room]
        conv_lhs =>
          arg 1; ext G
          arg 3; rw [fixed_challenge,dite_eq_left room]
        conv_lhs =>
          arg 1; ext G
          arg 4; ext i; rw [visits_challenge,dite_eq_left room]
        simp only [bind_mass]
        apply mix _ (by simp [STU.draw,Games.uniform])
        intro m
        apply mix _ (by simp [STU.draw,Games.uniform])
        intro s
        apply mix _ (by simp [Games.uniform])
        intro fresh
        let a := ((ks x).1,m,s)
        apply mean_row_le a
        intro r
        have step := fill_step L T a r
        dsimp [a] at step
        simp only [a,fill_row]
        simp_rw [step]
        exact ih _ d (rest _) _ _ _ _ (v.issue inj x m s (value L T a r)
          (by intro old; simp [value,a,old]) room)
      · apply mean_bound
        intro G
        unfold visitExcess
        dsimp only
        rw [fixed_challenge,fixed_challenge,dite_eq_right room,dite_eq_right room]
        conv_lhs => arg 4; ext i; rw [visits_challenge,dite_eq_right room]
        simp only [excess,
          sub_self,abs_zero,zero_mul,Finset.sum_const_zero]
        positivity
    · obtain ⟨i,c,s⟩ := x
      change 1 ≤ d at cost
      by_cases blocked : (c,s) ∈ h.entries i
      · unfold visitExcess
        dsimp only
        conv_lhs =>
          arg 1; ext G
          arg 2; rw [fixed_decap]
        conv_lhs =>
          arg 1; ext G
          arg 3; rw [fixed_decap]
        conv_lhs =>
          arg 1; ext G
          arg 4; ext i; rw [visits_decap]
        simp only [ite_eq_left blocked,Option.map_none]
        exact ih none d ((Within.mono (rest none)) (Nat.sub_le _ _)) seen h L T v
      let y := (findMessage P.enc (ks i).1 c s seen).map fun m => f ((ks i).1,m) (c,s)
      have step := ih y (d-1) (rest y) seen h L T v
      have charge := guess P ks v i c s blocked pos (spread i)
      have price : ε + ((d-1:ℕ):ℝ) * ε = (d:ℝ) * ε := by
        rw [Nat.cast_sub cost,Nat.cast_one]; ring
      refine le_trans ?_ ((add_le_add charge step).trans_eq price)
      rw [← mean_add_pointwise]
      apply mean_le
      intro G
      unfold visitExcess
      dsimp only
      conv_lhs => arg 2; rw [fixed_decap]
      conv_lhs => arg 3; rw [fixed_decap]
      conv_lhs => arg 4; ext j; rw [visits_decap]
      simp only [excess,ite_eq_right blocked,
        Bool.false_eq_true,ite_false,ite_true,y]
      split
      · rename_i same; rw [same,zero_add]
      · rw [← add_sub_assoc]
        exact sub_le_sub ((output_unit _ _ _).trans
          (le_add_of_nonneg_right (abs_nonneg _))) le_rfl


end
end Frodo.Security.GHS.ClassicalExplicit
