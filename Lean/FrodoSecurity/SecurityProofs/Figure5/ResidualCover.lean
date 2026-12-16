import SecurityProofs.Figure5.MatchingCCA
import SecurityProofs.AppendixC.STEventTrace

/-! The finite table used by the matching experiment already includes the
digest input of every public key that can occur in any user's position. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game
open scoped Classical
noncomputable section

open private ROMExt.reachable ROMExt.address from SecurityProofs.Shared.ROMExt
open private rows from SecurityProofs.Figure5.MatchingCCA

variable {PK SK C M S D R K SS X Y : Type}

private theorem key_mem (d : ProbComp (PK × SK)) (u : ℕ) (ps : Fin u → PK × SK)
    (hp : ps ∈ (STEventTrace.keys d u).support) (i : Fin u) :
    ps i ∈ d.support := by
  induction u with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [STEventTrace.keys] at hp
    obtain ⟨p,hp',h⟩ := (mem_support_bind_iff ..).mp hp
    obtain ⟨tail,ht,eq⟩ := (mem_support_bind_iff ..).mp h
    rw [support_pure, Set.mem_singleton_iff] at eq
    subst ps
    cases i using Fin.cases with
    | zero => exact hp'
    | succ j => simpa using ih tail ht j

private theorem reach_draw {ι : Type} {H : OracleSpec ι} [DecidableEq ι]
    [H.DecidableEq] [∀ i, Fintype (H.range i)]
    (d : ProbComp X) (x : X) (hx : x ∈ d.support) (k : X → PublicComp H Y)
    (i : ι) (a : H.domain i) (ha : a ∈ ROMExt.reachable (k x).run i) :
    a ∈ ROMExt.reachable ((liftM d : PublicComp H X) >>= k).run i := by
  induction d using OracleComp.inductionOn with
  | pure y =>
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst x
    simpa using ha
  | failure => simp at hx
  | query_bind n t f ih =>
    obtain ⟨v,_,hv⟩ := (mem_support_bind_iff ..).mp hx
    change a ∈ ROMExt.reachable (((OracleComp.lift (query (spec:=PublicOracles H) (.inl n) t)) >>=
      fun w => liftM (f w)) >>= k).run i
    rw [bind_assoc]
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ v,ih v hv⟩

private theorem reach_first {ι : Type} {H : OracleSpec ι} [DecidableEq ι]
    [H.DecidableEq] [∀ i, Fintype (H.range i)]
    (i : ι) (a : H.domain i) (k : H.range i → PublicComp H Y) :
    a ∈ ROMExt.reachable (OracleComp.lift (query (spec:=PublicOracles H) (.inr i) a) >>= k).run i :=
  Finset.mem_union_left _ (by simp [ROMExt.address])

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype SS] [Nonempty SS] [Fintype R] [Fintype K] [Nonempty K] [Fintype D] [SelectableType SS]

/-- Every key in a possible key vector can be generated in the first
position. The restored game always computes its digest before proceeding. -/
theorem rows_cover_keys (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (ps : Fin u → PK × SK)
    (hp : probOutput (STEventTrace.keys P.keygen u) ps ≠ 0) (i : Fin u) :
    w.pk (ps i).1 ∈ rows P w u cap A := by
  have hi := key_mem P.keygen u ps ((mem_support_iff_probOutput_ne_zero ..).mpr hp) i
  cases u with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    rw [markedWith, restore_bind, restore_lift, drawKeys]
    simp only [saltedFO, bind_assoc]
    unfold Figure5DecapGuessROM.support
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    refine reach_draw P.keygen (ps i) hi _ _ _ ?_
    let fb : K := Classical.arbitrary K
    have hn : fb ∈ (uniform K).support := by simp [uniform]
    refine reach_draw (uniform K) fb hn _ _ _ ?_
    simp only [sfoKeyAt, bind_assoc]
    apply reach_first

end
end Frodo.Security.Figure5Matching
