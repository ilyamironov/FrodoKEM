import Selector.ClassicalPlan
import Selector.ClassicalBudget

/-!
# Compile the actual public visit count into a bounded plan

Direct public reads use a cached seed. A plaintext check expands at most
one encryption seed and a successful challenge consumes one remaining
slot. Only the original program can make arbitrary tagged lookups.
-/
namespace Frodo.Security.GHS.Theorem7.Selected
open Games OracleComp OracleSpec UChallenge STChallenge USimulation
open GHS25.Selector.ClassicalAccess
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {PK M C S R I V : Type} {u cap b q e : ℕ}
  [DecidableEq PK] [DecidableEq M] [DecidableEq S] [DecidableEq C]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [SelectableType R]

local notation "Tab" => I ⊕ R → V
local notation "Memo" => Cache ((PK × M) × S) R

private def remaining (ctr : Counter u cap) : ℕ :=
  ∑ i, (cap - (ctr.entries i).length)

private theorem record_one (ctr : Counter u cap) (j : Fin u)
    (h : (ctr.entries j).length < cap) :
    remaining ctr = remaining (ctr.record j () h) + 1 := by
  have he : (1 : ℕ) = ∑ i : Fin u, if i = j then 1 else 0 := by simp
  unfold remaining
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i = j
  · subst i
    simp only [Hist.record_self, List.length_cons, ite_true]
    omega
  · simp [hij]

private theorem read_plan (pk : Fin u → PK) (inj : Function.Injective pk) (ic : Memo)
    (hid : Finset ((PK × M) × S)) (a : (PK × M) × S)
    (next : Tab → R → Memo → Fin u → ℝ≥0∞)
    (pos : 1 ≤ q)
    (ih : ∀ r ic', Plan b e (q-1) (fun T => next T r ic')) :
    Plan b e q (fun T => readVisits pk ic hid a (next T)) := by
  change Plan b e q (fun T i => readVisits pk ic hid a (next T) i)
  by_cases hit : a ∈ hid
  · simp only [readVisits, ite_eq_left hit]
    exact Plan.zero
  simp only [readVisits, ite_eq_right hit]
  cases h : ic () a with
  | some r => exact (ih r ic).weaken le_rfl le_rfl (Nat.sub_le _ _)
  | none =>
    obtain ⟨q',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have he : ∀ i j, pk i = a.1.1 → pk j = a.1.1 → i = j :=
      fun _ _ hi hj => inj (hi.trans hj.symm)
    have hh := Plan.random ($ᵗ R) (f := fun r T => next T r (ic.cacheQuery () a r))
      (fun r => ih r _)
    convert Plan.visit (fun i => pk i = a.1.1) he hh using 1
    · omega
    funext T i
    by_cases hi : pk i = a.1.1 <;> simp [hi]

theorem visit_plan (enc : PK → M → R → V → C) (pk : Fin u → PK)
    (inj : Function.Injective pk)
    {A : Tab → OracleComp (Source u PK M S C R) (Fin u × M)}
    (h : XBudget jointCost b q A) (ctr : Counter u cap) (ic : Memo)
    (hid : Finset ((PK × M) × S)) :
    Plan b (remaining ctr + q) q (fun T =>
      visits (fun p m r => enc p m r (T (.inr r))) pk (A T) ctr ic hid) := by
  let run := fun (T : Tab) (a : OracleComp (Source u PK M S C R) (Fin u × M)) =>
    visits (fun p m r => enc p m r (T (.inr r))) pk a (cap := cap)
  induction h generalizing ctr ic hid with
  | pure | failure => exact Plan.zero
  | @lookup b q x k _ ih =>
    exact Plan.tagged x (f := fun v T => run T (k v T) ctr ic hid) (fun v => ih v _ _ _)
  | @step b q i x k cost _ ih =>
    rcases i with (n | ⟨⟩) | (⟨⟩ | ⟨⟩)
    · let d : ProbComp _ := liftM (query (spec:=unifSpec) n x)
      exact Plan.random d (f := fun y T => run T (k y T) ctr ic hid) (fun y => ih y _ _ _)
    · change 1 ≤ q at cost
      exact read_plan pk inj ic hid x (fun T r ic' => run T (k r T) ctr ic' hid) cost
        (fun r ic' => (ih r ctr ic' hid).weaken le_rfl
          (Nat.add_le_add_left (Nat.sub_le q 1) _) le_rfl)
    · change Plan b (remaining ctr + q) q (fun T =>
        if room : (ctr.entries x).length < cap then
          avg (Games.uniform M) fun m => avg (Games.uniform S) fun s =>
            let a := ((pk x,m),s)
            if (ic () a).isSome ∨ a ∈ hid then fun _ => 0 else
              avg ($ᵗ R) (fun r => run T (k (enc (pk x) m r (T (.inr r)),s) T)
                (ctr.record x () room) ic (insert a hid))
        else fun _ => 0)
      by_cases room : (ctr.entries x).length < cap
      · let follow := fun (m : M) (s : S) (r : R) (v : V) (T : Tab) =>
          run T (k (enc (pk x) m r v,s) T) (ctr.record x () room) ic (insert ((pk x,m),s) hid)
        let answer := fun (m : M) (s : S) (T : Tab) =>
          if (ic () ((pk x,m),s)).isSome ∨ ((pk x,m),s) ∈ hid then (fun _ : Fin u => (0:ℝ≥0∞))
          else avg ($ᵗ R) fun r => follow m s r (T (.inr r)) T
        have branch (m : M) (s : S) : Plan b (remaining ctr + q) q (answer m s) := by
          unfold answer
          split
          · exact Plan.zero
          · apply Plan.random ($ᵗ R) (f := fun r T => follow m s r (T (.inr r)) T)
            intro r
            have hh := Plan.localEnc r (f := follow m s r)
              (fun v => ih (enc (pk x) m r v,s) (ctr.record x () room) ic (insert ((pk x,m),s) hid))
            change Plan b (remaining (ctr.record x () room) + q + 1) q _ at hh
            exact hh.weaken le_rfl (by rw [record_one ctr x room]; omega) le_rfl
        have hh := Plan.random (Games.uniform M)
          (f := fun m T => avg (Games.uniform S) (fun s => answer m s T))
          (fun m => Plan.random (Games.uniform S) (f := answer m) (branch m))
        simp only [dite_eq_left room]
        exact hh
      · simp only [dite_eq_right room]
        exact Plan.zero
    · rcases x with ⟨j,m,c,s⟩
      change 1 ≤ q at cost
      refine read_plan pk inj ic hid ((pk j,m),s)
        (fun T r ic' => run T (k (decide (c = enc (pk j) m r (T (.inr r)))) T) ctr ic' hid)
        cost ?_
      intro r ic'
      have hh := Plan.localEnc r
        (f := fun v T => run T (k (decide (c = enc (pk j) m r v)) T) ctr ic' hid)
        (fun v => ih (decide (c = enc (pk j) m r v)) ctr ic' hid)
      change Plan b (remaining ctr + (q-1) + 1) (q-1) _ at hh
      exact hh.weaken le_rfl (by omega) le_rfl

theorem initial_plan (enc : PK → M → R → V → C) (pk : Fin u → PK)
    (inj : Function.Injective pk)
    {A : Tab → OracleComp (Source u PK M S C R) (Fin u × M)}
    (h : XBudget jointCost b q A) (cap : ℕ) :
    Plan b (u * cap + q) q (fun T =>
      visits (fun p m r => enc p m r (T (.inr r))) pk (A T) (Hist.empty (limit := cap)) ∅ ∅) := by
  have he : remaining (Hist.empty (users := u) (limit := cap)) = u * cap := by
    simp [remaining, Hist.empty]
  rw [← he]
  exact visit_plan enc pk inj h _ _ _

end
end Frodo.Security.GHS.Theorem7.Selected
