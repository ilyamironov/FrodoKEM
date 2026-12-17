import SelectionMessage

/-! Public-key selection with access to both parts of the shared noise oracle.

A response law specifies the output distribution at a fixed table and public
key list. It subsumes quantum queries followed by a classical output. No
query bound is needed for the game identities or the statistical estimate.
The computational estimate separately requires a bounded implementation. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti
open Figure5MixtureSecurity SHAKEMatrix Figure5Expansion ExtractableFrodoFailure
open Frodo.KEM (Profile)
open GHS25.Selector.Seed (IsSelection)
open private report report_mean reorder selected_mean from PublicSelectionGame
open private Figure5QuantumCPA.mean_bind Figure5QuantumCPA.mean_pure
  from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev PublicSelection (p : Profile) (u : ℕ) :=
  Figure5Expansion.Table p → (Fin u → Pub p) → PMF (Option (Fin u))

abbrev PublicMessageSelection (p : Profile) (u : ℕ) :=
  Figure5Expansion.Table p → (Fin u → Pub p) → PMF (Option (Fin u × Field p))

variable {p : Profile} {u : ℕ} (base : Ietf.Primitives)

/-- The adversary selects from public keys before the challenger draws an
independent encryption seed. Abstention has zero payoff. -/
def publicSelFailMessage (s : PublicMessageSelection p u) : ℝ :=
  mean (tableLaw p) fun T => mean (flat (Fin u → Material p)) fun key =>
    mean (s T (fun i => (plainKey base T (key i)).1)) fun j =>
      j.elim 0 (fun pair => freshError base T (key pair.1) pair.2)

def PublicMessageSelection.user (s : PublicMessageSelection p u) : PublicSelection p u :=
  fun T pk => (s T pk).map (Option.map Prod.fst)

def PublicSelection.withZero (s : PublicSelection p u) : PublicMessageSelection p u :=
  fun T pk => (s T pk).map (Option.map (fun i => (i,Vector.replicate p.secBytes 0)))

def publicSelFail (s : PublicSelection p u) : ℝ :=
  mean (tableLaw p) fun T => mean (flat (Fin u → Material p)) fun key =>
    mean (s T (fun i => (plainKey base T (key i)).1)) fun j =>
      j.elim 0 (fun i => rate p T (key i).1)

/-- The failure event at fixed noise depends only on the chosen user. -/
theorem publicSelFailMessage_eq (s : PublicMessageSelection p u) :
    publicSelFailMessage base s = publicSelFail base s.user := by
  unfold publicSelFailMessage publicSelFail PublicMessageSelection.user
  simp only [PMF.map,Function.comp_apply,Figure5QuantumCPA.mean_bind,Figure5QuantumCPA.mean_pure,
    freshError_eq_rate]
  apply congrArg (mean (tableLaw p))
  funext T
  apply congrArg (mean (flat (Fin u → Material p)))
  funext key
  apply congrArg (mean (s T (fun i => (plainKey base T (key i)).1)))
  funext j
  cases j <;> rfl

theorem publicSelFail_withZero (s : PublicSelection p u) :
    publicSelFailMessage base s.withZero = publicSelFail base s := by
  rw [publicSelFailMessage_eq]
  have h : s.withZero.user = s := by
    funext T pk
    exact congrFun (congrFun (Selection.user_withZero (p:=p) (u:=u) (fun _ => s T)) (T .enc)) pk
  rw [h]

/-- Selectors confined to encryption queries retain their original win probability. -/
theorem publicSelFail_enc (s : Selection p u) :
    publicSelFail base (fun T => s (T .enc)) = selFail base s := by
  simp only [publicSelFail,selFail,freshError_eq_rate]

def PublicSelection.weights (s : PublicSelection p u) : Weight p u :=
  fun T pk _ _ i => (s T pk (some i)).toReal

theorem PublicSelection.weight_valid (s : PublicSelection p u) :
    ∀ T pk g fb, IsSelection (s.weights T pk g fb) :=
  fun T pk _ _ => Selection.valid (p:=p) (u:=u) (fun _ => s T) (T .enc) pk

/-- The digest oracle and fallback values are sampled by the reduction.
The expansion oracle is shared with the key-generation experiment. -/
def publicInduced (w : Weight p u) (val : ∀ T pk g fb, IsSelection (w T pk g fb)) :
    PublicSelection p u := fun T pk =>
  (flat (Fin u → Field p)).bind fun fb => (flat (G₁ p)).bind fun g =>
    report (w T pk g fb) (val T pk g fb)

variable [Fintype (Setup p u)]

/-- Equality before conditioning on any good-setup event. -/
theorem publicGame_eq (c : ℕ) (w : Weight p u)
    (val : ∀ T pk g fb, IsSelection (w T pk g fb)) :
    publicSelFail base (publicInduced w val) = mean (law p u) (fun θ => ∑ i,
      w θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
        rate p θ.2.1 (θ.1 i).1) := by
  rw [reorder]
  unfold publicSelFail publicInduced
  simp only [Figure5QuantumCPA.mean_bind, report_mean]
  rfl

theorem publicSelFail_eq (c : ℕ) (s : PublicSelection p u) :
    publicSelFail base s = mean (law p u) (fun θ => ∑ i,
      s.weights θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
        rate p θ.2.1 (θ.1 i).1) := by
  rw [reorder]
  unfold publicSelFail
  apply congrArg (mean (tableLaw p))
  funext T
  apply congrArg (mean (flat (Fin u → Material p)))
  funext key
  refine (selected_mean (p:=p) (u:=u) (fun _ => s T) (T .enc)
    (fun j => (plainKey base T (key j)).1) (fun i => rate p T (key i).1)).trans ?_
  let r := ∑ i, (s T (fun j => (plainKey base T (key j)).1) (some i)).toReal *
    rate p T (key i).1
  change r = mean (flat (Fin u → Field p)) (fun _ => mean (flat (G₁ p)) (fun _ => r))
  rw [const_mean,const_mean]

/-- Expected largest conditional error probability, including reuse of either
noise domain. The maximum is taken after averaging the fresh encryption seed. -/
def publicWorst (p : Profile) (u : ℕ) [NeZero u] [Fintype (Setup p u)] : ℝ :=
  mean (law p u) fun θ =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => rate p θ.2.1 (θ.1 i).1)

theorem publicSelFail_le_worst [NeZero u] (s : PublicSelection p u) :
    publicSelFail base s ≤ publicWorst p u := by
  rw [publicSelFail_eq base 1 s]
  unfold publicWorst
  apply mean_mono
  intro θ _
  let w := s.weights θ.2.1 (cfg base 1 θ).pubs θ.2.2 (fun j => (θ.1 j).2.2)
  let r := fun i => rate p θ.2.1 (θ.1 i).1
  let m := Finset.univ.sup' Finset.univ_nonempty r
  have hw : IsSelection w := s.weight_valid _ _ _ _
  have le (i : Fin u) : r i ≤ m := Finset.le_sup' r (Finset.mem_univ i)
  have nn : 0 ≤ m := (rate_nonneg ..).trans (le 0)
  exact GHS25.Selector.Seed.select_le hw nn le

/-- Union bound as a fallback when no sharper estimate of the maximum is available. -/
theorem publicWorst_le_union (p : Profile) (u : ℕ) [NeZero u] [Fintype (Setup p u)] :
    publicWorst p u ≤ u * table4 p := by
  let total := fun θ : Setup p u => ∑ i, rate p θ.2.1 (θ.1 i).1
  unfold publicWorst
  apply le_trans (b := mean (law p u) total)
  · apply mean_mono
    intro θ _
    apply Finset.sup'_le
    intro i _
    exact Finset.single_le_sum (f := fun j => rate p θ.2.1 (θ.1 j).1)
      (fun j _ => rate_nonneg ..) (Finset.mem_univ i)
  · rw [mean_law]
    simp only [total,const_mean,mean_sum,mean_rate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (tableFailureMass_lt p).le (Nat.cast_nonneg u)

end
end Frodo.Security.SeedOnly.Wire
