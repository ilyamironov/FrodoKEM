import Selector.ExplicitCompiler
import Selector.ClassicalCCA

/-!
# Prefix invariant for explicit rejection

The simulated transcript exposes a row of G through a public query or a
challenge. The list L records both kinds of exposure. Only public queries
populate the simulator's lookup log. For a row that first appeared in a
challenge, the corresponding ciphertext is forbidden to the issuing user.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games
open scoped Classical
noncomputable section

variable {PK SK M S C R : Type} {u cap : ℕ}

/-- T fixes the exposed rows of G. Every exposed row at an honest public
key either produces a forbidden challenge or is logged and decrypts to
its original message. No correctness assumption is needed on challenges. -/
structure Valid (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK)
    (seen : List ((PK × M × S) × R)) (h : Hist u cap (C × S))
    (L : List (PK × M × S)) (T : PK × M × S → R) : Prop where
  saved : ∀ a r, (a,r) ∈ seen → a ∈ L ∧ T a = r
  exposed : ∀ i m s, ((ks i).1,m,s) ∈ L →
    let a := ((ks i).1,m,s)
    let c := P.enc (ks i).1 m (T a)
    (c,s) ∉ h.entries i → (a,T a) ∈ seen ∧ P.dec (ks i).2 c = some m

namespace Valid

theorem empty (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (T : PK × M × S → R) :
    Valid P ks [] (Hist.empty (limit := cap)) [] T :=
  ⟨by simp, by simp⟩

variable {P : STU.Base PK SK C M R} {ks : Fin u → PK × SK}
  {seen : List ((PK × M × S) × R)} {h : Hist u cap (C × S)}
  {L : List (PK × M × S)} {T : PK × M × S → R}

variable [DecidableEq PK] [DecidableEq M] [DecidableEq S]

private theorem stable (a : PK × M × S) (r : R) (hr : a ∈ L → T a = r)
    (b : PK × M × S) (hb : b ∈ L) : Function.update T a r b = T b := by
  by_cases e : b = a
  · subst b; rw [Function.update_self,hr hb]
  · exact Function.update_of_ne e _ _

/-- Correct decryption need only be checked when a public G query first
exposes a row. A repeated query uses the previously fixed response. -/
theorem read (v : Valid P ks seen h L T) (a : PK × M × S) (r : R)
    (hr : a ∈ L → T a = r)
    (ok : a ∉ L → ∀ i, (ks i).1 = a.1 → P.dec (ks i).2 (P.enc a.1 a.2.1 r) = some a.2.1) :
    Valid P ks ((a,r) :: seen) h (a :: L) (Function.update T a r) := by
  constructor
  · intro b t got
    rcases List.mem_cons.mp got with eq | old
    · cases eq
      exact ⟨List.mem_cons_self, Function.update_self ..⟩
    · obtain ⟨hb,ht⟩ := v.saved _ _ old
      exact ⟨List.mem_cons_of_mem _ hb, (stable a r hr b hb).trans ht⟩
  · intro i m s exposed
    dsimp only
    by_cases old : ((ks i).1,m,s) ∈ L
    · rw [stable a r hr _ old]
      intro legal
      obtain ⟨got,dec⟩ := v.exposed i m s old legal
      exact ⟨List.mem_cons_of_mem _ got,dec⟩
    · obtain rfl := (List.mem_cons.mp exposed).resolve_right old
      rw [Function.update_self]
      exact fun _ => ⟨List.mem_cons_self,ok old i rfl⟩

/-- The challenge itself is excluded. Injectivity makes this sufficient
even though the game enforces the exclusion separately for each user. -/
theorem issue (v : Valid P ks seen h L T) (inj : Function.Injective (fun i => (ks i).1))
    (i : Fin u) (m : M) (s : S) (r : R)
    (hr : ((ks i).1,m,s) ∈ L → T ((ks i).1,m,s) = r) (room : (h.entries i).length < cap) :
    Valid P ks seen (h.record i (P.enc (ks i).1 m r,s) room) (((ks i).1,m,s) :: L)
      (Function.update T ((ks i).1,m,s) r) := by
  constructor
  · intro b t got
    obtain ⟨hb,ht⟩ := v.saved _ _ got
    exact ⟨List.mem_cons_of_mem _ hb, (stable _ r hr b hb).trans ht⟩
  · intro j x t exp
    dsimp only
    rcases List.mem_cons.mp exp with eq | old
    · obtain ⟨hp,hx,ht⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      obtain rfl := inj hp
      subst x; subst t
      simp
    · rw [stable _ r hr _ old]
      intro legal
      apply v.exposed j x t old
      intro prev
      apply legal
      by_cases eq : j = i
      · subst j; rw [Hist.record_self]; exact List.mem_cons_of_mem _ prev
      · rwa [Hist.record_other _ _ _ _ _ eq]

omit [DecidableEq M] in
/-- Any disagreement on a legal decapsulation witnesses a re-encryption
match at a row not exposed by a public query or a past challenge. -/
theorem miss [DecidableEq C] (v : Valid P ks seen h L T) (G : PK × M × S → R) (agree : ∀ a ∈ L, G a = T a)
    (i : Fin u) (c : C) (s : S) (legal : (c,s) ∉ h.entries i)
    (diff : STU.checked P (fun m t => G ((ks i).1,m,t)) (ks i).1 (ks i).2 (c,s) ≠
      findMessage P.enc (ks i).1 c s seen) :
    ∃ m, P.dec (ks i).2 c = some m ∧ ((ks i).1,m,s) ∉ L ∧
      P.enc (ks i).1 m (G ((ks i).1,m,s)) = c := by
  unfold findMessage at diff
  cases get : seen.find? (fun x => decide (x.1.1 = (ks i).1 ∧ x.1.2.2 = s ∧
      P.enc (ks i).1 x.1.2.1 x.2 = c)) with
  | some x =>
    have good := List.find?_some get
    rw [decide_eq_true_eq] at good
    rcases x with ⟨⟨p,m,t⟩,r⟩
    dsimp only at good
    obtain ⟨hp,ht,he⟩ := good
    subst p; subst t; subst c
    obtain ⟨old,hr⟩ := v.saved _ _ (List.mem_of_find?_eq_some get)
    have dec := (v.exposed i m s old (by rwa [hr])).2
    rw [hr] at dec
    rw [get] at diff
    exact False.elim (diff (by simp [STU.checked,dec,agree _ old,hr]))
  | none =>
    rw [get] at diff
    cases hd : P.dec (ks i).2 c with
    | none => simp [STU.checked,hd] at diff
    | some m =>
      by_cases hit : P.enc (ks i).1 m (G ((ks i).1,m,s)) = c
      · refine ⟨m,rfl,?_,hit⟩
        intro old
        rw [agree _ old] at hit
        have got := (v.exposed i m s old (by rwa [hit])).1
        exact List.find?_eq_none.mp get _ got (decide_eq_true ⟨rfl,rfl,hit⟩)
      · simp [STU.checked,hd, Ne.symm hit] at diff

end Valid
end
end Frodo.Security.GHS.ClassicalExplicit
