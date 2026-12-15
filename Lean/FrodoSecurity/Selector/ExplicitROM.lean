import Selector.ExplicitGame

/-!
# Public simulation in the GHS25 game

The passive attack on the original implicit game implements the cache
experiment at every fixed pair of tables. Its responses are independent of
all fallback secrets. The log of issued challenges encodes exactly the
membership checks in the per-user history.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec
open private Theorem8.view Theorem8.step Theorem8.public_step Theorem8.chal_step
  Theorem8.public_coin Theorem8.public_g Theorem8.public_f from SecurityProofs.GHS.Theorem8Game
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

variable {PK SK M S C R K α : Type} {u cap : ℕ}
  [DecidableEq PK] [DecidableEq C] [DecidableEq S]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (b : Bool)
  (g : PK × M → S → R) (f : PK × M → C × S → K)

private def Compatible (h : Hist u cap (C × S)) (issued : List (Fin u × C × S)) : Prop :=
  ∀ i ct, (i,ct) ∈ issued ↔ ct ∈ h.entries i

private theorem compatible_record (h : Hist u cap (C × S)) (issued : List (Fin u × C × S))
    (ok : Compatible h issued) (j : Fin u) (ct : C × S) (room) :
    Compatible (h.record j ct room) ((j,ct) :: issued) := by
  intro i a
  by_cases e : i = j
  · subst i; simp [ok j a]
  · simp [e, ok i a]

local notation "Src" => Theorem8.Source u PK M S C R K

private theorem view_eq (z : Fin u → M) (a : OracleComp Src α)
    (seen : List ((PK × M × S) × R)) (issued : List (Fin u × C × S))
    (h : Hist u cap (C × S)) (ok : Compatible h issued) :
    Theorem8.view (Theorem8.kem P) g f (fun i => ((ks i).1, ((ks i).2,(ks i).1), z i))
      b (compile P.enc (fun i => (ks i).1) a seen issued) h = fixed P ks b true g f a seen h := by
  let pub := fun i => (ks i).1
  induction a using OracleComp.inductionOn generalizing seen issued h with
  | pure x => rfl
  | failure => rfl
  | query_bind i x k ih =>
    rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · change Theorem8.view _ _ _ _ _
        (OracleComp.lift (query (spec:=Src) (.inl (.inl n)) x) >>= _) _ = _
      rw [Theorem8.step,Theorem8.public_step,Theorem8.public_coin]
      simp only [bind_assoc,pure_bind]
      exact congrArg (_ >>= ·) (funext fun v => ih v seen issued h ok)
    · rcases x with ⟨⟨p,m⟩,s⟩
      change Theorem8.view _ _ _ _ _
        (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inl ()))) ((p,m),s)) >>= _) _ = _
      rw [Theorem8.step,Theorem8.public_step,Theorem8.public_g]
      simp only [pure_bind]
      exact ih _ _ _ _ ok
    · rcases x with ⟨⟨p,m⟩,c,s⟩
      change Theorem8.view _ _ _ _ _
        (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inr ()))) ((p,m),c,s)) >>= _) _ = _
      rw [Theorem8.step,Theorem8.public_step,Theorem8.public_f]
      simp only [pure_bind]
      exact ih _ _ _ _ ok
    · change Fin u at x
      change Theorem8.view _ _ _ _ _
        (OracleComp.lift (query (spec:=Src) (.inr (.inl ())) x) >>= _) _ =
          fixed P ks b true g f
            (OracleComp.lift (query (spec:=Src) (.inr (.inl ())) x) >>= k) seen h
      rw [Theorem8.step,Theorem8.chal_step,fixed_challenge]
      by_cases room : (h.entries x).length < cap
      · rw [dite_eq_left room,dite_eq_left room,Theorem8.encaps_eval]
        simp only [bind_assoc,pure_bind]
        congr 1; funext m; congr 1; funext s; congr 1; funext fresh
        exact ih _ _ _ _ (compatible_record _ _ ok _ _ _)
      · rw [dite_eq_right room,dite_eq_right room]
        rfl
    · rcases x with ⟨j,c,s⟩
      change Theorem8.view _ _ _ _ _
        (match (if (j,c,s) ∈ issued then none else findMessage P.enc (pub j) c s seen) with
        | none => compile P.enc pub (k none) seen issued
        | some m =>
          OracleComp.lift (query (spec:=Src) (.inl (.inr (.inr ()))) ((pub j,m),c,s)) >>=
            fun y => compile P.enc pub (k (some y)) seen issued) _ =
          fixed P ks b true g f
            (OracleComp.lift (query (spec:=Src) (.inr (.inr ())) (j,c,s)) >>= k) seen h
      rw [fixed_decap]
      simp only [ok j (c,s),ite_true,pub]
      cases e : (if (c,s) ∈ h.entries j then none else findMessage P.enc (ks j).1 c s seen) with
      | none => exact ih none _ _ _ ok
      | some m =>
        change Theorem8.view _ _ _ _ _
          (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inr ()))) ((pub j,m),c,s)) >>= _) _ = _
        rw [Theorem8.step,Theorem8.public_step,Theorem8.public_f]
        simp only [pure_bind]
        exact ih _ _ _ _ ok

/-- No decapsulation oracle is needed for the simulated game. -/
theorem compiled_view (A : Theorem8.Attack u PK M S C R K) (cap : ℕ) (z : Fin u → M) :
    (STU.evaluate g f (Games.play
      (Games.ccaHandler (Theorem8.kem P) (fun i => ((ks i).1, ((ks i).2,(ks i).1), z i)) b)
      (passive P.enc A (fun i => (ks i).1)) (Hist.empty (limit:=cap))) >>= fun x => pure x.1) =
    fixed P ks b true g f (A (fun i => (ks i).1)) [] (Hist.empty (limit:=cap)) :=
  view_eq P ks b g f z _ [] [] _ (by simp [Compatible,Hist.empty])

end
end Frodo.Security.GHS.ClassicalExplicit
