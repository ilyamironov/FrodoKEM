import LazyFlow

/-! Check the actual source traversal against the existing residual CPA
tester, before marginalizing its random tables. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5Game Figure5ResidualCPA
open Figure5Public (addr)
open USimulation (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {PK SK C M S D R K SS X : Type} {u cap : ℕ}
variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]

theorem stream_bound (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (parse : D → S → Bits → Option M) (pub : Fin u → PK) (fb : Fin u → K)
    (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (hid : List Bits) (q : Log R)
    (a n : ℕ) (hs : Within (fun _ => 1) A a) (large : 5*a ≤ n) :
    Bound (stream P w dummy parse pub fb A h hid q) n := by
  induction A using OracleComp.inductionOn generalizing h hid q a n with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [stream_query]
    obtain ⟨positive,tail⟩ := hs
    change 1 ≤ a at positive
    have next := fun y h l q n => ih y h l q (a-1) n (tail y)
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · exact ⟨by omega,fun z => next z h hid q _ (by omega)⟩
    · exact ⟨by omega,fun z => next z.1 h hid q _ (by omega)⟩
    · simp only [step]
      split
      · trivial
      exact ⟨by omega,fun z => next _ h hid _ _ (by omega)⟩
    · exact ⟨by omega,fun z => next z.2.2.1 h hid q _ (by omega)⟩
    · simp only [step]
      split
      · refine ⟨by omega,fun m => ⟨by omega,fun s => ⟨by omega,fun dg => ?_⟩⟩⟩
        dsimp only
        split
        · trivial
        exact ⟨by omega,fun c => ⟨by omega,fun z => next _ _ _ _ _ (by omega)⟩⟩
      · trivial
    · obtain ⟨j,ct⟩ := t
      simp only [step]
      split
      · exact next none _ _ _ _ (by omega)
      refine ⟨by omega,fun dg => ?_⟩
      dsimp only
      split
      · exact ⟨by omega,fun y => ⟨by omega,fun z => next _ _ _ _ _ (by omega)⟩⟩
      exact ⟨by omega,fun z => next _ _ _ _ _ (by omega)⟩

theorem stream_exact (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (parse : D → S → Bits → Option M) (pub : Fin u → PK) (fb : Fin u → K)
    (ok : ∀ dg s x m, parse dg s x = some m ↔ x = addr w m s dg)
    (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (hid : List Bits) (q : Log R)
    (T : Bits → Cell D R SS K) (valid : ∀ e ∈ q, e.2 = (T e.1).2.1) :
    fixed T (stream P w dummy parse pub fb A h hid q) =
      testAt (tagged w (fun x => (T x).1) pub) (fun i => P.encrypt (pub i))
        (fun x => (T x).2.1) dummy
        (publicFlow P w (fun x => (T x).1) (fun x => (T x).2.2.2)
          (fun x => (T x).2.2.1) pub fb A h) hid.toFinset (q.map Prod.fst).toFinset := by
  induction A using OracleComp.inductionOn generalizing h hid q with
  | pure | failure => rfl
  | query_bind i t f ih =>
    rw [stream_query,publicFlow_query]
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · simp only [step,publicFlowStep,fixed,testAt]
      congr 1
      funext z
      exact ih z _ _ _ valid
    · exact ih _ _ _ _ valid
    · simp only [step,publicFlowStep,testAt,List.mem_toFinset]
      split
      · rfl
      have good : ∀ e ∈ (t,(T t).2.1)::q, e.2 = (T e.1).2.1 := by
        simp only [List.mem_cons]
        rintro e (rfl|he)
        · rfl
        exact valid e he
      rw [fixed]
      simpa only [List.map_cons,List.toFinset_cons] using ih ((T t).2.1,(T t).2.2.2) h hid _ good
    · exact ih _ _ _ _ valid
    · simp only [step,publicFlowStep]
      split
      · simp only [fixed,testAt]
        congr 1
        funext m
        congr 1
        funext s
        simp only [List.mem_toFinset,tagged]
        split
        · rfl
        simp only [fixed]
        congr 1
        funext c
        congr 1
        funext z
        simpa only [List.toFinset_cons,tagged,addr] using
          ih ((c,s),z) _ (addr w m s (T (w.pk (pub t))).1 :: hid) q valid
      · rfl
    · obtain ⟨j,ct⟩ := t
      simp only [step,publicFlowStep]
      split
      · exact ih _ _ _ _ valid
      rw [fixed,testAt,answer_eq w parse ok (fun i => P.encrypt (pub i))
        (fun x => (T x).1) pub (fun x => (T x).2.1) j ct q valid]
      cases reply (tagged w (fun x => (T x).1) pub) (fun i => P.encrypt (pub i))
        (fun x => (T x).2.1) (q.map Prod.fst).toFinset j ct <;>
        simp only [fixed, Option.elim] <;> exact ih _ _ _ _ valid

end
end Frodo.Security.Figure5Matching.Resources.Lazy
