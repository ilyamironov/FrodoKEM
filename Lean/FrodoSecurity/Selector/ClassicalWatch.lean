import Selector.ClassicalVisits

/-!
# A public failure selector for the classical overlap event

Only a new public address can expose a new error. The cost is the
expected number of first visits to each user, weighted by that user's
worst-message failure rate. The public process records its visits
without observing private correctness. Its terminal payoff is zero
until overlap, so no final plaintext guess enters this comparison.
-/
namespace Frodo.Security.GHS.Theorem7.Selected
open Games OracleComp OracleSpec UChallenge USimulation CorrectnessBudget
open STChallenge (Counter)
open scoped Classical ENNReal
open private addressed_risk from SecurityProofs.GHS.CheckLoss
open private Joint.insert_public Joint.insert_hidden from SecurityProofs.GHS.JointRead
open private probe aligned aligned_record close_pure close_fail from SecurityProofs.GHS.JointPlay
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {PK SK M C S R : Type} {u cap : ℕ}
  [DecidableEq PK] [DecidableEq M] [DecidableEq S] [DecidableEq C]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [SelectableType R]

def charge (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (v : Fin u → ℝ≥0∞) :=
  ∑ i, v i * worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R)) (ks i)

private theorem expectation {X : Type} [Fintype X] (P : STU.Base PK SK C M R)
    (ks : Fin u → PK × SK) (d : ProbComp X) (V : X → Fin u → ℝ≥0∞) :
    charge P ks (avg d V) = ∑' x, probOutput d x * charge P ks (V x) := by
  simp only [charge, avg, tsum_fintype, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem draw {X : Type} [Fintype X] (P : STU.Base PK SK C M R)
    (ks : Fin u → PK × SK) (d : ProbComp X) (f g : X → ProbComp Bool)
    (V : X → Fin u → ℝ≥0∞) (h : ∀ x, probOutput (f x) true ≤
      probOutput (g x) true + charge P ks (V x)) :
    probOutput (d >>= f) true ≤ probOutput (d >>= g) true + charge P ks (avg d V) := by
  rw [expectation]
  simp only [probOutput_bind_eq_tsum, ← tsum_add]
  exact tsum_le_tsum fun x => by rw [← mul_add]; exact mul_le_mul_right (h x) _

private theorem newPoint (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    (inj : Function.Injective (fun i => (ks i).1)) (a : PK × M) :
    (∑' r : R, probOutput ($ᵗ R) r * (if good P ks a r then 0 else 1)) ≤
    charge P ks (fun i => if (ks i).1 = a.1 then 1 else 0) := by
  by_cases addressed : ∃ i, (ks i).1 = a.1
  · obtain ⟨i,hi⟩ := addressed
    rw [tsum_fintype, addressed_risk P ks inj a i hi]
    unfold charge
    apply le_trans _ (Finset.single_le_sum (f := fun j =>
      (if (ks j).1 = a.1 then (1 : ℝ≥0∞) else 0) *
        worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R)) (ks j))
      (fun j _ => zero_le) (Finset.mem_univ i))
    rw [ite_eq_left hi, one_mul]
    exact Finset.le_sup (Finset.mem_univ a.2)
  · have safe (r : R) : good P ks a r := fun j hj => (addressed ⟨j,hj⟩).elim
    simp [safe]

variable {rc ic : Cache ((PK × M) × S) R} {seen hid : Finset ((PK × M) × S)}

private theorem readBound (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    (inj : Function.Injective (fun j => (ks j).1))
    (inv : Joint.Inv P ks true rc ic seen hid) (a : (PK × M) × S)
    (f d : R → PublicComp (Points PK M S R) Bool)
    (V : R → Cache ((PK × M) × S) R → Fin u → ℝ≥0∞)
    (h : ∀ rc' ic' r, Joint.Inv P ks true rc' ic' (insert a seen) hid →
      good P ks a.1 r →
      probOutput (close rc' (f r)) true ≤ probOutput (close ic' (d r)) true + charge P ks (V r ic')) :
    probOutput (close rc (read a >>= f)) true ≤
      probOutput (close ic (if a ∈ hid then pure true else read a >>= d)) true +
        charge P ks (readVisits (fun j => (ks j).1) ic hid a V) := by
  by_cases hit : a ∈ hid
  · rw [ite_eq_left hit, close_pure, probOutput_pure, ite_eq_left rfl]
    exact probOutput_le_one.trans le_self_add
  rw [ite_eq_right hit]
  cases cached : ic () a with
  | some r =>
    have visible : a ∈ seen := (inv.domain a).mpr (by simp [cached])
    rw [close_hit rc a r ((inv.agree a hit).trans cached), close_hit ic a r cached]
    have eq : readVisits (fun j => (ks j).1) ic hid a V = V r ic := by
      funext i; simp [readVisits, hit, cached]
    rw [eq]
    exact h rc ic r (by rw [Finset.insert_eq_of_mem visible]; exact inv) (inv.valid rfl a r cached)
  | none =>
    rw [close_miss rc a ((inv.agree a hit).trans cached), close_miss ic a cached]
    let W := fun r => V r (ic.cacheQuery () a r)
    have add : charge P ks (readVisits (fun j => (ks j).1) ic hid a V) =
        charge P ks (fun i => if (ks i).1 = a.1.1 then 1 else 0) +
        charge P ks (avg ($ᵗ R) W) := by
      simp only [charge, readVisits, ite_eq_right hit, cached, W, add_mul, Finset.sum_add_distrib]
    rw [add, expectation, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    refine le_trans ?_ (add_le_add le_rfl (add_le_add (newPoint P ks inj a.1) le_rfl))
    simp only [← tsum_add]
    apply tsum_le_tsum
    intro r
    simp only [← mul_add]
    apply mul_le_mul_right
    by_cases ok : good P ks a.1 r
    · rw [ite_eq_left ok, zero_add]
      exact h _ _ r (Joint.insert_public inv a hit r (fun _ => ok)) ok
    · rw [ite_eq_right ok]
      exact probOutput_le_one.trans (le_self_add.trans le_add_self)


private theorem challengeBound (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    (inv : Joint.Inv P ks true rc ic seen hid) (a : (PK × M) × S)
    (f d : R → PublicComp (Points PK M S R) Bool)
    (V : R → Fin u → ℝ≥0∞)
    (h : ∀ rc' r, Joint.Inv P ks true rc' ic seen (insert a hid) →
      probOutput (close rc' (f r)) true ≤ probOutput (close ic (d r)) true + charge P ks (V r)) :
    probOutput (close rc (read a >>= f)) true ≤
      probOutput (close ic (if a ∈ seen ∨ a ∈ hid then pure true else liftM ($ᵗ R) >>= d)) true +
      charge P ks (if (ic () a).isSome ∨ a ∈ hid then fun _ => 0 else avg ($ᵗ R) V) := by
  by_cases hit : a ∈ seen ∨ a ∈ hid
  · rw [ite_eq_left hit, close_pure, probOutput_pure, ite_eq_left rfl]
    exact probOutput_le_one.trans le_self_add
  have outside : ¬ ((ic () a).isSome ∨ a ∈ hid) :=
    fun e => hit (e.imp (inv.domain a).mpr id)
  have miss : ic () a = none := by
    cases cached : ic () a with
    | none => rfl
    | some r => exact (outside (.inl (by simp [cached]))).elim
  have realMiss := (inv.agree a (fun h => hit (.inr h))).trans miss
  rw [ite_eq_right hit, ite_eq_right outside, close_miss rc a realMiss, close_draw]
  exact draw P ks _ _ _ _ fun r => h _ r (Joint.insert_hidden inv a miss r)

/-- Preserve the real public transcript up to the first overlap or a bad fresh point.
The only secret predicate in the charge is a weight, never a branch condition. -/
private theorem watch_aux (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (dummy : M)
    (A : OracleComp (Source u PK M S C R) (Fin u × M))
    (inj : Function.Injective (fun j => (ks j).1))
    (h : Hist u cap M) (ctr : Counter u cap) (sync : aligned h ctr)
    (rc ic : Cache ((PK × M) × S) R) (seen hid : Finset ((PK × M) × S))
    (inv : Joint.Inv P ks true rc ic seen hid) :
    probOutput (close rc (watch P ks A h seen hid)) true ≤
      probOutput (close ic (probe P ks dummy A ctr seen hid)) true +
      charge P ks (visits P.enc (fun j => (ks j).1) A ctr ic hid) := by
  induction A using OracleComp.inductionOn generalizing h ctr rc ic seen hid with
  | pure v =>
    have separate : Disjoint seen hid := by
      refine Finset.disjoint_left.mpr fun a exposed hidden => ?_
      have visible := (inv.domain a).mp exposed
      simp [inv.hidden a hidden] at visible
    change probOutput (close rc (pure (decide (¬ Disjoint seen hid)))) true ≤ _
    rw [close_pure]
    simp [probOutput_pure, separate]
  | failure =>
    change probOutput (close rc failure) true ≤ _
    rw [close_fail]
    exact zero_le
  | query_bind i x k ih =>
    let pk := fun j => (ks j).1
    rcases i with (n | ⟨⟩) | (⟨⟩ | ⟨⟩)
    · let d : ProbComp _ := liftM (query (spec:=unifSpec) n x)
      change probOutput (close rc ((liftM d : PublicComp (Points PK M S R) _) >>= _)) true ≤
        probOutput (close ic ((liftM d : PublicComp (Points PK M S R) _) >>= fun y =>
          probe P ks dummy (k y) ctr seen hid)) true +
        charge P ks (avg d fun y => visits P.enc pk (k y) ctr ic hid)
      rw [close_draw, close_draw]
      exact draw P ks _ _ _ _ fun y => ih y h ctr sync rc ic seen hid inv
    · refine readBound P ks inj inv x
        (fun r => watch P ks (k r) h (insert x seen) hid)
        (fun r => probe P ks dummy (k r) ctr (insert x seen) hid)
        (fun r ic' => visits P.enc pk (k r) ctr ic' hid) ?_
      intro rc' ic' r inv' _
      exact ih r h ctr sync rc' ic' _ hid inv'
    · change probOutput (close rc (if room : (h.entries x).length < cap then _ else failure)) true ≤
        probOutput (close ic (if room : (ctr.entries x).length < cap then do
          let a ← drawAddress pk x
          if a ∈ seen ∨ a ∈ hid then pure true else do
            let ct ← (basePKE (S:=S) P).enc (pk x) a.1.2
            probe P ks dummy (k (ct,a.2)) (ctr.record x () room) seen (insert a hid)
          else pure false)) true +
        charge P ks (if room : (ctr.entries x).length < cap then
          avg (Games.uniform M) fun m => avg (Games.uniform S) fun s =>
            let a := ((pk x,m),s)
            if (ic () a).isSome ∨ a ∈ hid then fun _ => 0 else
              avg ($ᵗ R) (fun r => visits P.enc pk (k (P.enc (pk x) m r,s))
                (ctr.record x () room) ic (insert a hid))
          else fun _ => 0)
      by_cases room : (h.entries x).length < cap
      · have can : (ctr.entries x).length < cap := (sync x) ▸ room
        simp only [dite_eq_left room, dite_eq_left can, drawAddress, basePKE, Games.PKE.enc,
          bind_assoc, pure_bind]
        rw [close_draw rc (Games.uniform M), close_draw ic (Games.uniform M)]
        apply draw
        intro m
        rw [close_draw rc (Games.uniform S), close_draw ic (Games.uniform S)]
        apply draw
        intro s
        let a := ((pk x,m),s)
        let ct := fun r => (P.enc (pk x) m r,s)
        refine challengeBound P ks inv a
          (fun r => watch P ks (k (ct r)) (h.record x m room) seen (insert a hid))
          (fun r => probe P ks dummy (k (ct r)) (ctr.record x () can) seen (insert a hid))
          (fun r => visits P.enc pk (k (ct r)) (ctr.record x () can) ic (insert a hid)) ?_
        intro rc' r inv'
        exact ih _ _ _ (aligned_record sync x m room can) rc' ic seen _ inv'
      · rw [dite_eq_right room, close_fail]
        exact zero_le
    · obtain ⟨j,m,c,s⟩ := x
      let a := ((pk j,m),s)
      refine readBound P ks inj inv a
        (fun r => watch P ks (k (decide (c = P.enc (pk j) m r) &&
          decide (P.dec (ks j).2 c = some m))) h (insert a seen) hid)
        (fun r => probe P ks dummy (k (decide (c = P.enc (pk j) m r))) ctr (insert a seen) hid)
        (fun r ic' => visits P.enc pk (k (decide (c = P.enc (pk j) m r))) ctr ic' hid) ?_
      intro rc' ic' r inv' good
      have same : (decide (c = P.enc (pk j) m r) && decide (P.dec (ks j).2 c = some m)) =
          decide (c = P.enc (pk j) m r) := by
        by_cases e : c = P.enc (pk j) m r
        · simp [e]
          exact good j rfl
        · simp [e]
      rw [same]
      exact ih _ h ctr sync rc' ic' _ hid inv'

theorem watch_selected (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (dummy : M)
    (a : OracleComp (Source u PK M S C R) (Fin u × M)) (cap : ℕ)
    (inj : Function.Injective (fun j => (ks j).1)) :
    probOutput (close ∅ (watch P ks a (Hist.empty (limit:=cap)) ∅ ∅)) true ≤
      probOutput (close ∅ (online P (fun j => (ks j).1) dummy true
        (compileAt P (fun j => (ks j).1) a) (Hist.empty (limit:=cap)) ∅ ∅)) true +
      charge P ks (visits P.enc (fun j => (ks j).1) a (Hist.empty (limit:=cap)) ∅ ∅) :=
  watch_aux P ks dummy a inj (Hist.empty (limit:=cap)) Hist.empty
    (fun _ => rfl) ∅ ∅ ∅ ∅ (Joint.empty P ks true)

end
end Frodo.Security.GHS.Theorem7.Selected
