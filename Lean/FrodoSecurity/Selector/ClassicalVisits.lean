import SecurityProofs.GHS.JointPlay

/-! The classical public simulation counts each newly exposed address once.
It stops on overlaps and never runs decryption. -/
namespace Frodo.Security.GHS.Theorem7.Selected
open Games OracleComp OracleSpec UChallenge STChallenge USimulation
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

variable {PK M C S R : Type} {u cap : ℕ}
  [DecidableEq PK] [DecidableEq M] [DecidableEq S] [DecidableEq C]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [SelectableType R]

def avg {X : Type} (d : ProbComp X) (f : X → Fin u → ℝ≥0∞) (i : Fin u) : ℝ≥0∞ :=
  ∑' x, probOutput d x * f x i

def readVisits (pk : Fin u → PK) (ic : Cache ((PK × M) × S) R)
    (hid : Finset ((PK × M) × S)) (a : (PK × M) × S)
    (k : R → Cache ((PK × M) × S) R → Fin u → ℝ≥0∞) (i : Fin u) : ℝ≥0∞ :=
  if a ∈ hid then 0 else
    match ic () a with
    | some r => k r ic i
    | none => (if pk i = a.1.1 then 1 else 0) +
        avg ($ᵗ R) (fun r => k r (ic.cacheQuery () a r)) i

/-- Expected counts by user in the public simulation. The inputs are
public keys, encryption and the program, with no secret-key inputs. -/
def visits (enc : PK → M → R → C) (pk : Fin u → PK)
    (A : OracleComp (Source u PK M S C R) (Fin u × M)) :
    Counter u cap → Cache ((PK × M) × S) R → Finset ((PK × M) × S) → Fin u → ℝ≥0∞ :=
  A.construct' (fun _ _ _ _ _ => 0)
    (fun i x _ next ctr ic hid => match i,x,next with
    | .inl (.inl n),a,k =>
        let d : ProbComp _ := liftM (query (spec:=unifSpec) n a)
        avg d (fun y => k y ctr ic hid)
    | .inl (.inr ()),a,k =>
        readVisits pk ic hid a (fun r ic' => k r ctr ic' hid)
    | .inr (.inl ()),j,k => if room : (ctr.entries j).length < cap then
        avg (Games.uniform M) fun m => avg (Games.uniform S) fun s =>
          let a := ((pk j,m),s)
          if (ic () a).isSome ∨ a ∈ hid then fun _ => 0 else
            avg ($ᵗ R) (fun r => k (enc (pk j) m r,s) (ctr.record j () room) ic (insert a hid))
      else fun _ => 0
    | .inr (.inr ()),(j,m,c,s),k =>
        readVisits pk ic hid ((pk j,m),s) (fun r ic' =>
          k (decide (c = enc (pk j) m r)) ctr ic' hid))
    (fun _ _ _ _ => 0)

private theorem sum_avg_le {X : Type} [Fintype X] (d : ProbComp X)
    (f : X → Fin u → ℝ≥0∞) (b : ℝ≥0∞) (bound : ∀ x, ∑ i, f x i ≤ b) :
    ∑ i, avg d f i ≤ b := by
  simp only [avg, tsum_fintype]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ x, probOutput d x * b := Finset.sum_le_sum (fun x _ => mul_le_mul_right (bound x) _)
    _ ≤ b := by
      rw [← Finset.sum_mul]
      apply mul_le_of_le_one_left'
      simpa only [tsum_fintype] using (show ∑' x, probOutput d x ≤ 1 from tsum_probOutput_le_one)

private theorem sum_readVisits_le (pk : Fin u → PK) (inj : Function.Injective pk)
    (ic : Cache ((PK × M) × S) R)
    (hid : Finset ((PK × M) × S)) (a : (PK × M) × S)
    (k : R → Cache ((PK × M) × S) R → Fin u → ℝ≥0∞)
    (q : ℕ) (pos : 1 ≤ q)
    (bound : ∀ r ic', ∑ i, k r ic' i ≤ ((q-1:ℕ):ℝ≥0∞)) :
    (∑ i, readVisits pk ic hid a k i) ≤ (q:ℝ≥0∞) := by
  by_cases hit : a ∈ hid
  · simp [readVisits, hit]
  simp only [readVisits, ite_eq_right hit]
  cases cached : ic () a with
  | some r =>
    exact (bound r ic).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  | none =>
    have owner : ∑ i, (if pk i = a.1.1 then (1:ℝ≥0∞) else 0) ≤ 1 := by
      by_cases h : ∃ i, pk i = a.1.1
      · obtain ⟨i,hi⟩ := h
        simp [← hi, inj.eq_iff]
      · simp [show ∀ i, pk i ≠ a.1.1 from not_exists.mp h]
    simp only [Finset.sum_add_distrib]
    have he : 1 + ((q-1:ℕ):ℝ≥0∞) = (q:ℝ≥0∞) := by
      have e : 1 + (q-1) = q := by omega
      simpa using congrArg (fun n : ℕ => (n:ℝ≥0∞)) e
    refine (add_le_add owner ?_).trans_eq he
    exact sum_avg_le _ _ _ (fun r => bound r _)

/-- A counter divided by q gives the output probabilities of a public
selector with the unused mass assigned to abstention. -/
theorem sum_visits_le (enc : PK → M → R → C) (pk : Fin u → PK)
    (A : OracleComp (Source u PK M S C R) (Fin u × M))
    (q : ℕ) (hq : Within jointCost A q) (inj : Function.Injective pk)
    (ctr : Counter u cap) (ic : Cache ((PK × M) × S) R) (hid : Finset ((PK × M) × S)) :
    (∑ i, visits enc pk A ctr ic hid i) ≤ (q:ℝ≥0∞) := by
  induction A using OracleComp.inductionOn generalizing q ctr ic hid with
  | pure | failure =>
    change (∑ _ : Fin u, (0:ℝ≥0∞)) ≤ _
    simp
  | query_bind i x k ih =>
    obtain ⟨cost, rest⟩ := hq
    rcases i with (n | ⟨⟩) | (⟨⟩ | ⟨⟩)
    · let d : ProbComp _ := liftM (query (spec:=unifSpec) n x)
      change (∑ i, avg d (fun y => visits enc pk (k y) ctr ic hid) i) ≤ _
      exact sum_avg_le _ _ _ (fun y => ih y q (rest y) ctr ic hid)
    · change 1 ≤ q at cost
      change (∑ i, readVisits pk ic hid x (fun r ic' => visits enc pk (k r) ctr ic' hid) i) ≤ _
      exact sum_readVisits_le _ inj _ _ _ _ q cost (fun r ic' => ih r (q-1) (rest r) ctr ic' hid)
    · change (∑ i, (if room : (ctr.entries x).length < cap then
          avg (Games.uniform M) fun m => avg (Games.uniform S) fun s =>
            let a := ((pk x,m),s)
            if (ic () a).isSome ∨ a ∈ hid then fun _ => 0 else
              avg ($ᵗ R) (fun r => visits enc pk (k (enc (pk x) m r,s))
                (ctr.record x () room) ic (insert a hid))
        else fun _ => 0) i) ≤ _
      split
      · apply sum_avg_le
        intro m
        apply sum_avg_le
        intro s
        split
        · simp
        · exact sum_avg_le _ _ _ (fun r => ih _ q (rest _) _ _ _)
      · simp
    · obtain ⟨j,m,c,s⟩ := x
      change 1 ≤ q at cost
      change (∑ i, readVisits pk ic hid ((pk j,m),s)
        (fun r ic' => visits enc pk (k (decide (c = enc (pk j) m r))) ctr ic' hid) i) ≤ _
      exact sum_readVisits_le _ inj _ _ _ _ q cost (fun _ ic' => ih _ (q-1) (rest _) ctr ic' hid)

end
end Frodo.Security.GHS.Theorem7.Selected
