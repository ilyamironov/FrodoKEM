import Selector.ExplicitGame
import SecurityProofs.Shared.ProbCompLaws

/-!
# Admissible classical attacks

A legal program returns a guess on every path and respects each user's
challenge limit. A decapsulation may be refused or explicitly rejected.
Both lead to an ordinary continuation with the answer `none`.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec
noncomputable section

variable {PK SK M S C R K α : Type} {u cap : ℕ}

local notation "Src" => Theorem8.Source u PK M S C R K

/-- Count a challenge before following its continuation. Public queries,
private coins and decapsulation requests leave the history unchanged. -/
def LegalFrom (a : OracleComp Src α) : Hist u cap (C × S) → Prop :=
  a.construct' (fun _ _ => True)
    (fun i t _ next h => match i,t,next with
      | .inr (.inl ()),j,k =>
        ∃ room : (h.entries j).length < cap, ∀ v, k v (h.record j v.1 room)
      | .inr (.inr ()),_,k => ∀ v, k v h
      | .inl _,_,k => ∀ v, k v h)
    (fun _ => False)

/-- The challenge cap and the requirement to return a bit apply on all
branches, for every public-key list and every sequence of replies. -/
def Legal (cap : ℕ) (A : Theorem8.Attack u PK M S C R K) : Prop :=
  ∀ pk, LegalFrom (A pk) (Hist.empty (limit := cap))

variable [DecidableEq PK] [DecidableEq C] [DecidableEq S]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (b sim : Bool)
  (g : PK × M → S → R) (f : PK × M → C × S → K)

private theorem total_from (a : OracleComp Src α) (seen : List ((PK × M × S) × R))
    (h : Hist u cap (C × S)) (ok : LegalFrom a h) :
    probFailure (fixed P ks b sim g f a seen h) = 0 := by
  induction a using OracleComp.inductionOn generalizing seen h with
  | pure => simp
  | failure => exact False.elim ok
  | query_bind i x k ih =>
    change probFailure (fixed P ks b sim g f
      (OracleComp.lift (query (spec:=Src) i x) >>= k) seen h) = 0
    rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · rw [fixed_coin]
      exact ProbCompLaws.total_bind _ _ (probFailure_query (spec:=unifSpec) n x)
        (fun v => ih v seen h (ok v))
    · rcases x with ⟨⟨p,m⟩,s⟩
      rw [fixed_g]
      exact ih _ _ _ (ok _)
    · rw [fixed_f]
      exact ih _ _ _ (ok _)
    · obtain ⟨room,next⟩ := ok
      rw [fixed_challenge, dite_eq_left room]
      refine ProbCompLaws.total_bind _ _ (by simp [STU.draw,Games.uniform]) (fun m => ?_)
      refine ProbCompLaws.total_bind _ _ (by simp [STU.draw,Games.uniform]) (fun s => ?_)
      refine ProbCompLaws.total_bind _ _ (by simp [Games.uniform]) (fun y => ?_)
      exact ih _ _ _ (next _)
    · rcases x with ⟨j,c,s⟩
      rw [fixed_decap]
      exact ih _ _ _ (ok _)

/-- The same structural condition suffices for the real and simulated
games, independently of the two oracle tables and the hidden bit. -/
theorem fixed_total {A : Theorem8.Attack u PK M S C R K} (legal : Legal cap A) :
    probFailure (fixed P ks b sim g f (A (fun i => (ks i).1)) []
      (Hist.empty (limit := cap))) = 0 :=
  total_from P ks b sim g f _ _ _ (legal _)

end
end Frodo.Security.GHS.ClassicalExplicit
