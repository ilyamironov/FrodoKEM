import LazyGuard
import IndexDrawRun
import IndexStream

/-! The replay counter consumes one slot per accepted challenge. The
warm-up reads and all local controller operations leave this quota intact.
The bound holds for each execution, with no averaging over answers. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Game
open Figure5Public (addr)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
variable {u cap : ℕ} {PK SK C M S D R K SS X O : Type}
variable (k : Keys u D M S C) (w : Wire PK C M S D K K)
    (P : ExplicitPKE PK SK C M R) (dummy : M) (pub : Fin u → PK)

private theorem quota_issue (cap : ℕ) (st : Store) (i : Fin u) (ct : C × S) (x : Bits) :
    (fun j => if j = i then cap - count k st j - 1 else cap - count k st j) =
      (fun j => cap - count k (issue k st i ct x) j) := by
  funext j
  by_cases e : j = i
  · subst j; simp [issue,count,Nat.sub_sub]
  · simp [issue,count,k.user_inj.eq_iff,e]

private theorem warm_quota (xs : List (Fin u)) (cont : Owners u → Plan (Lazy.Cell D R SS K) u M C)
    (q : Fin u → ℕ) (h : ∀ owners, Lazy.Quota (cont owners).tree q) :
    Lazy.Quota (warm k w pub xs cont).tree q := by
  induction xs generalizing cont with
  | nil => exact h .empty
  | cons i xs ih =>
    rw [warm]
    apply ih
    intro owners y
    exact h _

section
variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]

theorem stream_quota (cap : ℕ) (fb : Fin u → K) (owners : Owners u)
    (A : OracleComp (Source u D R K SS C S) X) (st : Store) :
    Lazy.Quota (stream k w P dummy pub cap fb owners A st).tree (fun i => cap - count k st i) := by
  induction A using OracleComp.inductionOn generalizing st with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [stream_query,Plan.tree]
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · exact fun x => ih x st
    · exact fun y => ih y.1 st
    · simp only [step]
      split
      · exact True.intro
      exact fun y => ih (y.2.1,y.2.2.2) _
    · exact fun y => ih y.2.2.1 st
    · simp only [step]
      split
      next room =>
        simp only [Plan.tree,Lazy.Quota]
        intro m s dg
        split
        · exact True.intro
        refine ⟨Nat.sub_pos_of_lt room,fun c z => ?_⟩
        rw [quota_issue k cap st t (c,s) (addr w m s dg.1)]
        exact ih ((c,s),z) _
      · exact True.intro
    · obtain ⟨i,ct⟩ := t
      simp only [step]
      split
      · exact ih none st
      split
      · exact fun _ y => ih (some y.2.2.1) st
      · exact fun y => ih (some y.2.2.1) st

theorem program_quota [Fintype K] [Nonempty K] (cap : ℕ) (A : Attack u PK D R K SS C S) :
    Lazy.Quota (program k w P dummy pub cap A).tree (fun _ => cap) := by
  intro fb
  apply warm_quota
  intro owners
  simpa only [count,Trie.get_empty,Option.getD_none,Nat.sub_zero] using
    stream_quota k w P dummy pub cap fb owners (A pub) {}

end

private theorem debit (q : Fin u → ℕ) (i : Fin u) (pos : 0 < q i) :
    (∑ j, if j = i then q j - 1 else q j) + 1 = ∑ j, q j := by
  have eq : (∑ j, ((if j = i then q j - 1 else q j) + (if j = i then 1 else 0))) =
      ∑ j, q j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j = i
    · subst j; simp [Nat.sub_add_cancel pos]
    · simp [e]
  rw [Finset.sum_add_distrib] at eq
  simpa using eq

private theorem tally_spent {a : Lazy.Tree O u M C} {t : Trie O} {s b h r m d c : ℕ}
    {p : Path a t s b h r m} (w : Draw.Tally p d c) (q : Fin u → ℕ)
    (hq : Lazy.Quota a q) : c ≤ ∑ i, q i := by
  induction w generalizing q with
  | done => exact Nat.zero_le _
  | draw x _ ih | hit _ x _ _ ih | miss _ x _ _ ih => exact ih q (hq x)
  | challenge i _ _ x _ ih =>
    rw [← debit q i hq.1]
    exact Nat.add_le_add_right (ih _ (hq.2 x)) _

theorem tally_quota {a : Lazy.Tree O u M C} (h : Lazy.Quota a (fun _ => cap))
    (z : Counted a .empty) {d c : ℕ} (w : Draw.Tally z.path d c) : c ≤ u*cap := by
  simpa using tally_spent w (fun _ => cap) h

end
end Frodo.Security.Figure5Matching.Resources.Indexed
