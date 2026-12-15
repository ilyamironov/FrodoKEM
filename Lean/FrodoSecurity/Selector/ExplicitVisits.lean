import Selector.ExplicitGame
import Selector.ClassicalCCA

/-!
# Public selection for classical explicit rejection

Count every public G call that names a user's key. The simulator knows the
two tables and the challenge bit in this experiment. Its inputs contain
neither secret keys nor a decryption oracle. On distinct public keys each
call adds at most one to the sum of the counts.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec UCCAAverage USimulation
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {PK M S C R K α : Type} {u cap : ℕ}
  [DecidableEq PK] [DecidableEq C] [DecidableEq S]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  (enc : PK → M → R → C) (pk : Fin u → PK) (b : Bool)
  (g : PK × M → S → R) (f : PK × M → C × S → K)

local notation "Src" => Theorem8.Source u PK M S C R K

/-- Expected number of G calls per user on the public simulation path.
The expectation integrates private coins and challenge randomness. -/
def visits (a : OracleComp Src α) :
    List ((PK × M × S) × R) → Hist u cap (C × S) → Fin u → ℝ :=
  a.construct' (fun _ _ _ _ => 0)
    (fun i t _ next seen h j => match i,t,next with
    | .inl (.inl n),t,k =>
      expect (OracleComp.lift (query (spec:=unifSpec) n t)) fun v => k v seen h j
    | .inl (.inr (.inl ())),((p,m),s),k =>
      let r := g (p,m) s
      (if pk j = p then 1 else 0) + k r (((p,m,s),r) :: seen) h j
    | .inl (.inr (.inr ())),a,k => k (f a.1 a.2) seen h j
    | .inr (.inl ()),i,k =>
      if room : (h.entries i).length < cap then
        expect (STU.draw M) fun m => expect (STU.draw S) fun s =>
        expect (Games.uniform K) fun fresh =>
          let p := pk i
          let ct := (enc p m (g (p,m) s),s)
          k (ct,if b then fresh else f (p,m) ct) seen (h.record i ct room) j
      else 0
    | .inr (.inr ()),(i,c,s),k =>
      let p := pk i
      let ans := if (c,s) ∈ h.entries i then none else findMessage enc p c s seen
      k (ans.map fun m => f (p,m) (c,s)) seen h j)
    (fun _ _ _ => 0)

section Equations
variable (seen : List ((PK × M × S) × R)) (h : Hist u cap (C × S)) (i : Fin u)

@[simp] theorem visits_pure (x : α) :
    visits enc pk b g f (pure x) seen h i = 0 := rfl

@[simp] theorem visits_failure :
    visits enc pk b g f (α:=α) failure seen h i = 0 := rfl

@[simp] theorem visits_coin (n : ℕ) (t : Unit) (k : Fin (n+1) → OracleComp Src α) :
    visits enc pk b g f (OracleComp.lift (query (spec:=Src) (.inl (.inl n)) t) >>= k) seen h i =
      expect (OracleComp.lift (query (spec:=unifSpec) n t)) fun v =>
        visits enc pk b g f (k v) seen h i := rfl

@[simp] theorem visits_g (p : PK) (m : M) (s : S) (k : R → OracleComp Src α) :
    visits enc pk b g f
      (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inl ()))) ((p,m),s)) >>= k) seen h i =
    (if pk i = p then 1 else 0) +
      visits enc pk b g f (k (g (p,m) s)) (((p,m,s),g (p,m) s) :: seen) h i := rfl

@[simp] theorem visits_f (a : (PK × M) × C × S) (k : K → OracleComp Src α) :
    visits enc pk b g f
      (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inr ()))) a) >>= k) seen h i =
    visits enc pk b g f (k (f a.1 a.2)) seen h i := rfl

@[simp] theorem visits_challenge (j : Fin u) (k : (C × S) × K → OracleComp Src α) :
    visits enc pk b g f
      (OracleComp.lift (query (spec:=Src) (.inr (.inl ())) j) >>= k) seen h i =
      (if room : (h.entries j).length < cap then
        expect (STU.draw M) fun m => expect (STU.draw S) fun s =>
        expect (Games.uniform K) fun fresh =>
          let p := pk j
          let ct := (enc p m (g (p,m) s),s)
          visits enc pk b g f (k (ct,if b then fresh else f (p,m) ct)) seen (h.record j ct room) i
      else 0) := rfl

@[simp] theorem visits_decap (j : Fin u) (c : C) (s : S) (k : Option K → OracleComp Src α) :
    visits enc pk b g f
      (OracleComp.lift (query (spec:=Src) (.inr (.inr ())) (j,c,s)) >>= k) seen h i =
      (let p := pk j
       let ans := if (c,s) ∈ h.entries j then none else findMessage enc p c s seen
       visits enc pk b g f (k (ans.map fun m => f (p,m) (c,s))) seen h i) := rfl

end Equations

private theorem avg_nonneg {X : Type} [Fintype X] (d : ProbComp X)
    (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) : 0 ≤ expect d w :=
  Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (nn x)

theorem visits_nonneg (a : OracleComp Src α)
    (seen : List ((PK × M × S) × R)) (h : Hist u cap (C × S)) (i : Fin u) :
    0 ≤ visits enc pk b g f a seen h i := by
  induction a using OracleComp.inductionOn generalizing seen h with
  | pure | failure => exact le_rfl
  | query_bind j x k ih =>
    have eq : (liftM (query (spec:=Src) j x) : OracleComp Src _) = OracleComp.lift (query (spec:=Src) j x) := rfl
    simp only [eq]
    rcases j with (n | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · rw [visits_coin]
      exact avg_nonneg _ _ (fun v => ih v seen h)
    · obtain ⟨⟨p,m⟩,s⟩ := x
      rw [visits_g]
      exact add_nonneg (by split <;> simp) (ih _ _ _)
    · rw [visits_f]; exact ih _ _ _
    · rw [visits_challenge]
      split
      · exact avg_nonneg _ _ fun _ => avg_nonneg _ _ fun _ => avg_nonneg _ _ fun _ => ih _ _ _
      · exact le_rfl
    · obtain ⟨j,c,s⟩ := x
      rw [visits_decap]
      exact ih _ _ _

private theorem sum_avg_le {X : Type} [Fintype X] (d : ProbComp X)
    (w : X → Fin u → ℝ) (q : ℕ) (bound : ∀ x, ∑ i, w x i ≤ (q:ℝ)) :
    ∑ i, expect d (fun x => w x i) ≤ (q:ℝ) := by
  unfold expect
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ x, (probOutput d x).toReal * (q:ℝ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) ENNReal.toReal_nonneg
    _ ≤ (q:ℝ) := by
      rw [← Finset.sum_mul]
      apply mul_le_of_le_one_left (by positivity)
      rw [← ENNReal.toReal_sum (fun _ _ => probOutput_ne_top)]
      apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
      simpa only [tsum_fintype, ENNReal.ofReal_one] using
        (show ∑' x, probOutput d x ≤ 1 from tsum_probOutput_le_one)

/-- With distinct keys the expected total count cannot exceed the public
G budget, even if an attack aborts or reuses addresses. -/
theorem sum_visits_le (a : OracleComp Src α) (q : ℕ) (hq : Within UQueryExtraction.gCost a q)
    (inj : Function.Injective pk) (seen : List ((PK × M × S) × R)) (h : Hist u cap (C × S)) :
    ∑ i, visits enc pk b g f a seen h i ≤ (q:ℝ) := by
  induction a using OracleComp.inductionOn generalizing q seen h with
  | pure | failure =>
    change (∑ _ : Fin u, (0:ℝ)) ≤ _
    simp
  | query_bind j x k ih =>
    obtain ⟨cost, rest⟩ := hq
    have eq : (liftM (query (spec:=Src) j x) : OracleComp Src _) = OracleComp.lift (query (spec:=Src) j x) := rfl
    simp only [eq]
    rcases j with (n | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · conv_lhs => arg 2; ext i; rw [visits_coin]
      apply sum_avg_le
      intro v
      exact ih v q (rest v) seen h
    · obtain ⟨⟨p,m⟩,s⟩ := x
      change 1 ≤ q at cost
      have owner : ∑ i, (if pk i = p then (1:ℝ) else 0) ≤ 1 := by
        by_cases hit : ∃ i, pk i = p
        · obtain ⟨i,hi⟩ := hit
          simp [← hi, inj.eq_iff]
        · simp [show ∀ i, pk i ≠ p from not_exists.mp hit]
      conv_lhs => arg 2; ext i; rw [visits_g]
      rw [Finset.sum_add_distrib]
      have he : 1 + ((q-1:ℕ):ℝ) = (q:ℝ) := by rw [Nat.cast_sub cost]; simp
      exact (add_le_add owner (ih _ (q-1) (rest _) _ _)).trans_eq he
    · conv_lhs => arg 2; ext i; rw [visits_f]
      exact ih _ q (rest _) _ _
    · conv_lhs => arg 2; ext i; rw [visits_challenge]
      by_cases room : (h.entries x).length < cap
      · simp only [dite_eq_left room]
        apply sum_avg_le
        intro m
        apply sum_avg_le
        intro s
        apply sum_avg_le
        intro fresh
        exact ih _ q (rest _) _ _
      · simp [room]
    · obtain ⟨j,c,s⟩ := x
      conv_lhs => arg 2; ext i; rw [visits_decap]
      exact ih _ q (rest _) _ _

end
end Frodo.Security.GHS.ClassicalExplicit
