import SecurityProofs.Figure5.ResidualShared

/-! Enlarge the finite tape to a common cover for all setup choices.
The full final-input event has the same probability on every such cover.
The residual is a subevent of it. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game DeferredSampling Figure5MatchingWatch
open Figure5CrossReject (win)
open UCCAAverage (expect mean_expect)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

open private rows reference fixed_score trace avg mean_avg from SecurityProofs.Figure5.MatchingCCA
open private avg_eq_expect fixed_components from SecurityProofs.Figure5.ResidualReference

variable {PK SK C M S D R K SS : Type} [Fintype S] [Nonempty S]

private theorem score_sub (enc : C × S → K → Bits) (k : Bits → K)
    (a : Tree C S K) (log : List (Entry C S)) (seen : Finset Bits) :
    score enc false k a log seen ≤ score enc true k a log seen ∧
      score enc false k a log seen ≤ 1 := by
  induction a generalizing log seen with
  | stop => simp [score]
  | draw X next ih =>
    simp only [score]
    exact ⟨mean_le _ _ fun v => (ih v _ _).1,
      (mean_le _ (fun _ => 1) fun v => (ih v _ _).2).trans_eq (mean_const _)⟩
  | read x next ih => exact ih (k x) _ _
  | issue row next ih =>
    simp only [score]
    exact ⟨mean_le _ _ fun v => (ih v _ _).1,
      (mean_le _ (fun _ => 1) fun v => (ih v _ _).2).trans_eq (mean_const _)⟩
  | ordinary x next ih =>
    simp only [score]
    split
    · simp
    · exact ih log seen
  | reject ct fb next ih =>
    simp only [score, Bool.false_eq_true, ite_false, ite_true]
    have sub : addresses enc k (log.filter (fun e => decide (e.2 ∈ seen))) ⊆ addresses enc k log := by
      intro x hx
      simp only [addresses, List.mem_toFinset, List.mem_map, List.mem_filter] at hx ⊢
      obtain ⟨e,⟨h,_⟩,p⟩ := hx
      exact ⟨e,h,p⟩
    split
    next yes => simp [sub yes]
    next =>
      split
      · exact ⟨(ih log seen).2,(ih log seen).2⟩
      · exact ih log seen

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
  [Fintype D] [Nonempty D] [Fintype PK] [Fintype SK] [SelectableType SS]

theorem residual_le_full (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) :
    residual P w u cap A ≤ reference P w u cap A (fun k a => score (encode w) true k a [] ∅) := by
  unfold residual
  rw [reference_eq,reference_eq]
  apply mean_le
  intro x
  exact exp_mono _ _ _ fun ps _ => (score_sub (encode w) (keyAt x) (build P w u cap A x ps) [] ∅).1

variable [SelectableType D] [SelectableType (R × K)]

private theorem on_cover (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (b : Finset Bits) (cover : rows P w u cap A ⊆ b) :
    (win (runROM (watch (markedWith P w (Figure5GameSelected.selectedDec P w) u cap A) ∅))).toReal =
      mean (fun x : Tape u b D R SS K => expect (STEventTrace.keys P.keygen u) fun ps =>
        score (encode w) true (keyAt x) (build P w u cap A x ps) [] ∅) := by
  apply (Figure5DecapGuessROM.average _ b (Finset.Subset.trans Finset.subset_union_left cover) true).trans
  simp only [mean_prod]
  apply congrArg mean
  funext d
  apply congrArg mean
  funext r
  rw [mean_comm]
  apply congrArg mean
  funext f
  change mean (fun k => (win (view (Figure5DecapGuessROM.assemble b d r k f)
    (markedWith P w (Figure5GameSelected.selectedDec P w) u cap A) ∅)).toReal) = _
  simp_rw [fixed_score P w same u cap A b d r f]
  rw [mean_avg, avg_eq_expect, Figure5ResidualCPA.split_keys]
  apply congrArg mean
  funext fb
  rw [mean_expect]
  apply congrArg (expect _)
  funext ps
  apply congrArg mean
  funext k
  obtain ⟨hd, hr, hf, hk⟩ := fixed_components (u:=u) (b:=b) (D:=D) (R:=R) (SS:=SS) (K:=K)
    (d,r,f,fb,k)
  dsimp only at hd hr hf hk
  unfold trace build
  rw [hk, hd, hr, hf]

theorem common_cover (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (b : Finset Bits) (cover : rows P w u cap A ⊆ b) :
    reference P w u cap A (fun k a => score (encode w) true k a [] ∅) =
      mean (fun x : Tape u b D R SS K => expect (STEventTrace.keys P.keygen u) fun ps =>
        score (encode w) true (keyAt x) (build P w u cap A x ps) [] ∅) := by
  rw [reference_eq, ← on_cover P w same u cap A b cover]
  exact (on_cover P w same u cap A _ (Finset.Subset.refl _)).symm

end
end Frodo.Security.Figure5Matching
