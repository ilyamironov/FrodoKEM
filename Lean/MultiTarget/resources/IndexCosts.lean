import IndexWarm

/-! Pathwise bounds. The prefix that reads all digests is counted once.
For the rest of the run the only multiplicative overhead in the number
of derivation queries is the largest realized digest bucket. -/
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

private theorem peel (a x : ℕ) (h : 1 ≤ a) : (a-1)*x+x = a*x := by
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h]

private theorem cheaper (g m r x : ℕ) (h : 1 ≤ g) (b : r ≤ m) :
    (g-1)*m*x+r*x ≤ g*m*x := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ ((Nat.add_le_add_left b _).trans_eq (peel g m h))

include hs in
theorem stream_fits (cap : ℕ) (fb : Fin u → K) (dg : Fin u → D)
    (A : OracleComp (Source u D R K SS C S) X) (st : Store)
    (a g m n t v e : ℕ)
    (ha : Within (fun _ => 1) A a) (hg : Within publicG₂ A g) (hm : Owners.mult (labels k dg) ≤ m)
    (hn : 5*a ≤ n) (ht : a*rate k + g*m*visit k ≤ t)
    (hv : a*growth k + g*m*(k.cipherWidth+1) ≤ v) (he : g*m ≤ e) :
    (stream k w P dummy pub cap fb (Owners.build (labels k dg)) A st).Fits n t v e := by
  induction A using OracleComp.inductionOn generalizing st a g n t v e with
  | pure | failure => exact True.intro
  | query_bind i x f ih =>
    rw [stream_query]
    obtain ⟨pos,tail⟩ := ha
    obtain ⟨gp,gt⟩ := hg
    change 1 ≤ a at pos
    have r := request_le k i
    have wt := peel a (rate k) pos
    have wv := peel a (growth k) pos
    refine ⟨by omega,Nat.zero_le _,Nat.zero_le _,?_⟩
    have next := fun y st n t v e => ih y st (a-1) (g-publicG₂ i) n t v e (tail y) (gt y)
    have tw : (a-1)*rate k + g*m*visit k ≤ t-request k i := by omega
    have vw : (a-1)*growth k + g*m*(k.cipherWidth+1) + growth k ≤ v := by omega
    clear r ht hv wt wv
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> simp only [publicG₂,Nat.sub_zero] at next
    · exact ⟨by omega,fun z => next z st _ _ _ _ (by omega) tw (by omega) he⟩
    · exact ⟨by omega,fun z => next z.1 st _ _ _ _ (by omega) tw (by omega) he⟩
    · simp only [step]
      split
      · exact True.intro
      refine ⟨by omega,fun y => ?_⟩
      change 1 ≤ g at gp
      let b := indexRow k (Owners.build (labels k dg)) (fun i => P.encrypt (pub i)) st.matchesByKey x y.2.1
      obtain ⟨hc,hw,hsz⟩ := indexRow_cost k dg (fun i => P.encrypt (pub i)) st.matchesByKey x y.2.1
      have cb : b.calls ≤ m := hc.trans hm
      have time := (Nat.add_le_add_left (batch_le k b hw) ((g-1)*m*visit k)).trans
        (cheaper g m b.calls (visit k) gp cb)
      have size := store_size k st x b hsz
      have grow := cheaper g m b.calls (k.cipherWidth+1) gp cb
      have allow : k.splitWidth+2 ≤ growth k := by unfold growth; omega
      have left := peel g m gp
      dsimp only [b] at cb time size grow
      refine ⟨?_,?_,?_,next (y.2.1,y.2.2.2) (storeRow k st x b) _ _ _ _ ?_ ?_ ?_ ?_⟩ <;> omega
    · exact ⟨by omega,fun z => next z.2.2.1 st _ _ _ _ (by omega) tw (by omega) he⟩
    · simp only [step]
      split
      · refine ⟨by omega,fun m => ⟨by omega,fun s => ⟨by omega,fun dg => ?_⟩⟩⟩
        dsimp only
        split
        · exact True.intro
        refine ⟨by omega,fun c => ⟨by omega,fun z => ?_⟩⟩
        have hx := k.split_len _ _ m s ((hs _ dg.1 m s).mpr rfl)
        have size : (issue k st x (c,s) (addr w m s dg.1)).size ≤ st.size + growth k :=
          issue_size k st x (c,s) _ hx
        exact ⟨Nat.zero_le _,by omega,Nat.zero_le _,
          next ((c,s),z) _ _ _ _ _ (by omega) tw (by omega) he⟩
      · exact True.intro
    · obtain ⟨j,ct⟩ := x
      simp only [step]
      split
      · exact next none _ _ _ _ _ (by omega) tw (by omega) he
      split
      · exact ⟨by omega,fun y => ⟨by omega,fun z =>
          next _ _ _ _ _ _ (by omega) tw (by omega) he⟩⟩
      · exact ⟨by omega,fun z => next _ _ _ _ _ _ (by omega) tw (by omega) he⟩

include hs in
theorem single_bucket (cap : ℕ) (fb : Fin u → K) (dg : Fin u → D)
    (A : OracleComp (Source u D R K SS C S) X) (st : Store)
    (a g : ℕ) (ha : Within (fun _ => 1) A a) (hg : Within publicG₂ A g)
    (inj : Function.Injective dg) :
    (stream k w P dummy pub cap fb (Owners.build (labels k dg)) A st).Fits (5*a)
      (a*rate k+g*visit k) (a*growth k+g*(k.cipherWidth+1)) g := by
  have uniq := Owners.mult_unique (labels k dg) (k.digest_inj.comp inj)
  exact stream_fits k w hs P dummy pub cap fb dg A st a g 1 _ _ _ _
    ha hg uniq le_rfl (by simp) (by simp) (by simp)

variable [Nonempty D] [Fintype K] [Nonempty K]

include hs in
theorem program_fits (cap : ℕ) (A : Attack u PK D R K SS C S) (a g : ℕ)
    (ha : Within (fun _ => 1) (A pub) a) (hg : Within publicG₂ (A pub) g) :
    (program k w P dummy pub cap A).Fits (5*a+u+1)
      (a*rate k+g*u*visit k+u*warmRate k)
      (a*growth k+g*u*(k.cipherWidth+1)+u*(k.digestWidth+4)) (g*u) := by
  refine ⟨Nat.succ_pos _,fun fb => ?_⟩
  simpa only [List.length_finRange,Nat.add_sub_cancel] using
    warm_fits k w pub (List.finRange u) (List.nodup_finRange u) (5*a)
      (a*rate k+g*u*visit k) (a*growth k+g*u*(k.cipherWidth+1)) (g*u)
      (fun owners => stream k w P dummy pub cap fb owners (A pub) {})
      (fun dg => stream_fits k w hs P dummy pub cap fb dg (A pub) {} a g u _ _ _ _
        ha hg (Owners.mult_le _) le_rfl le_rfl le_rfl le_rfl)

end
end Frodo.Security.Figure5Matching.Resources.Indexed
