import SecurityProofs.Figure5.MatchingCompile
import SecurityProofs.Figure5.MatchingWatch

/-! Fixed-table semantics of the matching trace for the selected Figure 5 game. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec DeferredSampling Figure5Game Figure5MatchingWatch
open Figure5CrossReject (win)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 350000
variable {PK SK C M R S K D SS X : Type} {u cap : ℕ} [SelectableType SS]

private theorem view_final (T : Tables D R K SS) (a : Bits)
    (k : SS → Program D R K SS X) (hid : Finset Bits) :
    (win (view T (liftOriginal (originalQuery .F a) >>= k) hid)).toReal =
      if a ∈ hid then 1 else (win (view T (k (T.F a)) hid)).toReal := by
  rw [view_f]
  split <;> simp [win]

private theorem coin_mean (n : ℕ) (f : Fin (n+1) → ProbComp Bool) :
    (win (OracleComp.lift (query (spec:=unifSpec) n ()) >>= f)).toReal =
      mean (fun v => (win (f v)).toReal) := uniform_then f true

private theorem if_miss {p : Prop} [Decidable p] {a b : ℝ} (e : a = b) :
    (if p then 1 else a) = (if p then 1 else b) := by rw [e]

open private enc_eq from SecurityProofs.Figure5.ChallengeRepeatGame

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS] [SelectableType D] [SelectableType (R × K)]

/-- The full score tests exactly the later final-hash accesses of the game.
A rejected decapsulation never uses the prekey component of its derivation
query, so it can be compiled without marking that prekey as exposed. -/
theorem view_compile (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key) (T : Tables D R K SS) (ks : Keys u PK SK K D)
    (A : OracleComp (Source u D R K SS C S) X) (h : Hist u cap (C × S))
    (log : List (Entry C S)) (seen : Finset Bits) (post : X × Hist u cap (C × S) → Bool) :
    (win (view T (markedPlayWith P w (Figure5GameSelected.selectedDec P w) ks A h >>=
      fun z => pure (post z)) (addresses (encode w) (fun x => (T.G₂ x).2) log))).toReal =
      score (encode w) true (fun x => (T.G₂ x).2)
        (compile P w T.G₁ (fun x => (T.G₂ x).1) T.F ks A h) log seen := by
  induction A using OracleComp.inductionOn generalizing h log seen with
  | pure _ =>
    change (win (pure false)).toReal = 0
    simp [win]
  | failure =>
    change (win failure).toReal = 0
    simp [win]
  | query_bind i t k ih =>
    simp only [markedPlayWith,simulateQ_query_bind,StateT.run_bind,Function.comp_apply,
      bind_assoc,compile_query]
    rcases i with i | (⟨⟩ | ⟨⟩)
    · change (win (view T ((liftOriginal (OracleComp.lift (query
        (spec:=PublicOracles (hashSpec D R K SS)) i t)) >>= fun v => pure (v,h)) >>= _) _)).toReal = _
      simp only [bind_assoc,pure_bind]
      rcases i with n | (⟨⟩ | ⟨⟩ | ⟨⟩)
      · cases t
        rw [view_coin,coin_mean]
        exact congrArg mean (funext fun v => ih v h log seen)
      · change (win (view T (liftOriginal (originalQuery .G₁ t) >>= _) _)).toReal = _
        rw [view_g1]
        exact ih (T.G₁ t) h log seen
      · change (win (view T (liftOriginal (originalQuery .G₂ t) >>= _) _)).toReal = _
        rw [view_g2]
        exact ih (T.G₂ t) h log (insert t seen)
      · change (win (view T (liftOriginal (originalQuery .F t) >>= _) _)).toReal = _
        rw [view_final]
        exact if_miss (ih (T.F t) h log seen)
    · change (win (view T ((if r : (h.entries t).length < cap then
          markedEnc P w (ks t).1 >>= fun z => pure (z,h.record t z.1 r)
        else failure) >>= _) _)).toReal = _
      by_cases room : (h.entries t).length < cap
      · rw [dite_eq_left room,bind_assoc]
        simp only [pure_bind]
        rw [enc_eq]
        simp only [Figure5ChallengeRepeat.encQuery,view_draw,
          win,UCCAAverage.uniform_mass,compileStep,dite_eq_left room,score]
        apply congrArg mean
        funext m
        apply congrArg mean
        funext s
        rw [view_g1,view_g2,view_hidden,uniform_then]
        apply congrArg mean
        funext z
        let row := issueRow P w T.G₁ (fun x => (T.G₂ x).1) (ks t).1 m s
        let ct := (row.1,s)
        simpa only [addresses,List.map_cons,List.toFinset_cons] using!
          ih (ct,z) (h.record t ct room) ((ct,row.2) :: log) seen
      · rw [dite_eq_right room]
        simp [compileStep,room,view_failure,win,score]
    · obtain ⟨j,ct⟩ := t
      change (win (view T ((liftOriginal (allowedDecaps (withDecap P w
        (Figure5GameSelected.selectedDec P w)) (fun i => (ks i).2) h j ct) >>=
          fun v => pure (v,h)) >>= _) _)).toReal = _
      simp only [bind_assoc,pure_bind,allowedDecaps,compileStep]
      by_cases refused : ct ∈ h.entries j
      · simp only [ite_eq_left refused,liftOriginal,simulateQ_pure,pure_bind]
        exact ih none h log seen
      · have lb {Y Z : Type} (a : PublicComp (hashSpec D R K SS) Y)
            (b : Y → PublicComp (hashSpec D R K SS) Z) :
            liftOriginal (a >>= b) = (liftOriginal a >>= fun v => liftOriginal (b v)) :=
          simulateQ_bind ..
        simp only [ite_eq_right refused,withDecap,Figure5GameSelected.selectedDec,map_eq_bind_pure_comp,
          Function.comp_def,same]
        rw [lb,lb,bind_assoc,bind_assoc,view_g2]
        split
        · rw [view_final]
          simp only [score,encode,liftOriginal,simulateQ_pure,pure_bind]
          exact if_miss (ih _ h log (insert _ seen))
        · rw [view_final]
          simp only [score,encode,liftOriginal,simulateQ_pure,pure_bind,ite_true]
          exact if_miss (ih _ h log seen)

end
end Frodo.Security.Figure5Matching
