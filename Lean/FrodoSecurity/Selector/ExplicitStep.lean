import Selector.ExplicitCharge
import Selector.ExplicitInvariant

/-! # Private draws and re-encryption checks in the explicit game -/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec DeferredSampling UCCAAverage USimulation
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 155000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8000

variable {PK SK C M S R K : Type} {u cap : ℕ}
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

/-- Subtracting the expected charge before averaging makes the same
induction work for both public calls and privately sampled challenges. -/
def excess (w : I → ℝ) (p q : ℝ) (v : I → ℝ) :=
  |p - q| - ∑ i, v i * w i

theorem expect_abs (d : ProbComp X) (v : X → ℝ) :
    |expect d v| ≤ expect d (fun x => |v x|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum (fun x _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])

theorem mix (d : ProbComp X) (ok : probFailure d = 0) (w : I → ℝ)
    (p q : Y → X → ℝ) (v : Y → I → X → ℝ) (z : ℝ)
    (next : ∀ x, mean (fun y => excess w (p y x) (q y x) (fun i => v y i x)) ≤ z) :
    mean (fun y => excess w (expect d (p y)) (expect d (q y))
      (fun i => expect d (v y i))) ≤ z := by
  refine le_trans (b := mean (fun y => expect d fun x =>
    excess w (p y x) (q y x) (fun i => v y i x))) (mean_le _ _ ?_) ?_
  · intro y
    have h := expect_abs d (fun x => p y x - q y x)
    simp only [expect,mul_sub,Finset.sum_sub_distrib] at h
    simp only [excess,expect,mul_sub,Finset.sum_sub_distrib]
    apply sub_le_sub h
    apply le_of_eq
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  · rw [mean_expect]
    exact (UCandidateAverage.expect_le d _ _ next).trans_eq (expect_const d ok z)

/-- A legal discrepancy at a decapsulation request needs a correct
guess at the unexposed G row of the actual plaintext. -/
theorem guess (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    {seen : List ((PK × M × S) × R)} {h : Hist u cap (C × S)}
    {L : List (PK × M × S)} {T : PK × M × S → R} (v : Valid P ks seen h L T)
    (i : Fin u) (c : C) (s : S) (legal : (c,s) ∉ h.entries i)
    {ε : ℝ} (pos : 0 ≤ ε) (spread : GHS5.Spread P (ks i).1 ε) :
    mean (fun G => if STU.checked P (fun m t => fill L T G ((ks i).1,m,t))
        (ks i).1 (ks i).2 (c,s) = findMessage P.enc (ks i).1 c s seen
        then (0:ℝ) else 1) ≤ ε := by
  have need (G : PK × M × S → R) := v.miss (fill L T G) (fun a ha => by simp [fill,ha]) i c s legal
  cases e : P.dec (ks i).2 c with
  | none =>
    apply mean_bound
    intro G
    split
    · exact pos
    · obtain ⟨m,hm,_⟩ := need G ‹_›
      simp [e] at hm
  | some m =>
    let a := ((ks i).1,m,s)
    let bad := Finset.univ.filter fun r => P.enc (ks i).1 m r = c
    refine le_trans ?_ ((add_zero ε).le)
    have hb : (bad.card : ℝ) / Fintype.card R ≤ ε := by
      convert spread m c using 4
      ext x
      simp [bad]
    apply mean_bad a _ bad le_rfl hb
    · intro G; split <;> norm_num
    intro r miss
    apply mean_bound
    intro G
    split
    · exact le_rfl
    · obtain ⟨m',hm,fresh,yes⟩ := need (Function.update G a r) ‹_›
      obtain rfl := Option.some.inj (hm.symm.trans e)
      exact (miss (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [fill,fresh,a] using yes⟩)).elim


end
end Frodo.Security.GHS.ClassicalExplicit
