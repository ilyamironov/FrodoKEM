import IndexStream
import IndexWarm

/-! A coupling at every fixed oracle, including arbitrary digest collisions.
Precomputing all owners changes neither answer selection nor stopping. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Game
open Figure5Public (addr)
open USimulation (Within)
open Figure5CrossReject (publicG₂)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {u cap : ℕ} {PK SK C M S D R K SS X : Type}
variable (k : Keys u D M S C) (w : Wire PK C M S D K K)
    (parse : D → S → Bits → Option M)
    (hs : ∀ x d m s, k.split x = some (d,m,s) ↔ x = addr w m s d)
    (hp : ∀ d s x m, parse d s x = some m ↔ x = addr w m s d)

variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
variable (P : ExplicitPKE PK SK C M R) (dummy : M) (pub : Fin u → PK)
variable [DecidableEq C] [DecidableEq S]

include hs hp in
theorem fixed_stream (T : Bits → Lazy.Cell D R SS K) (fb : Fin u → K)
    (A : OracleComp (Source u D R K SS C S) X) (st : Store) (h : Hist u cap (C × S))
    (hid : List Bits) (q : Lazy.Log R)
    (a : Good k w parse (fun i => (T (w.pk (pub i))).1) (fun i => P.encrypt (pub i)) st h hid q) :
    Lazy.fixed T (stream k w P dummy pub cap fb
      (Owners.build (labels k (fun i => (T (w.pk (pub i))).1))) A st).tree =
      Lazy.fixed T (Lazy.stream P w dummy parse pub fb A h hid q) := by
  induction A using OracleComp.inductionOn generalizing st h hid q with
  | pure | failure => rfl
  | query_bind i t f ih =>
    rw [stream_query,Lazy.stream_query,Plan.tree]
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · simp only [step,Plan.tree,Lazy.step,Lazy.fixed]
      congr 1
      funext z
      exact ih z _ _ _ _ a
    · exact ih _ _ _ _ _ a
    · simp only [step,Lazy.step,a.secret]
      split
      · rfl
      exact ih ((T t).2.1,(T t).2.2.2) _ _ _ _ (Good.logged k w parse hs hp _ _ a t (T t).2.1)
    · exact ih _ _ _ _ _ a
    · simp only [step,Lazy.step,a.counts]
      split
      · rename_i room
        simp only [Plan.tree,Lazy.fixed]
        congr 1
        funext m
        congr 1
        funext s
        let x := addr w m s (T (w.pk (pub t))).1
        have hx := k.split_len x _ m s ((hs _ _ _ _).mpr (show x = addr w m s (T (w.pk (pub t))).1 from rfl))
        have seen := a.seen x hx
        unfold x at seen
        simp only [seen,a.secret]
        simp only [addr]
        by_cases coll : x ∈ q.map Prod.fst ∨ x ∈ hid
        · unfold x addr at coll; simp only [coll,↓reduceIte,Plan.tree]
        unfold x addr at coll
        simp only [coll,↓reduceIte]
        simp only [Plan.tree,Lazy.fixed]
        congr 1
        funext c
        congr 1
        funext z
        exact ih ((c,s),z) _ _ _ _ (Good.issued k w parse _ _ a t (c,s) x hx room)
      · rfl
    · obtain ⟨j,ct⟩ := t
      simp only [step,Lazy.step,a.played]
      split
      · exact ih none _ _ _ _ a
      simp only [a.answer,Lazy.fixed]
      cases e : Lazy.answer w parse (P.encrypt (pub j)) (T (w.pk (pub j))).1 ct q
      · exact ih _ _ _ _ _ a
      · exact ih _ _ _ _ _ a

variable [Fintype K] [Nonempty K]

include hs hp in
theorem fixed_program (cap : ℕ) (A : Attack u PK D R K SS C S) (T : Bits → Lazy.Cell D R SS K) :
    Lazy.fixed T (program k w P dummy pub cap A).tree =
      Lazy.fixed T (Lazy.program P w dummy u cap A parse pub) := by
  simp only [program,Plan.tree,Lazy.program,Lazy.fixed]
  congr 1
  funext fb
  rw [fixed_warm]
  exact fixed_stream k w parse hs hp P dummy pub T fb (A pub) {} _ [] [] (start_good ..)

end
end Frodo.Security.Figure5Matching.Resources.Indexed
