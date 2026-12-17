import SelTransferTable

/-! Dependence on the entire encryption tag is harmless for the transfer:
only key labels are hidden when bounding the loss from observing key noise.
The tree below witnesses an identity between probabilities. The fresh
selector retains its original implementation and may be quantum. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Figure5Matching Figure5MeasuredMulti DeferredSampling
open Frodo.KEM (Profile)
open GHS25.Selector.ClassicalAccess
open GHS25.Selector.Seed (IsSelection E_const)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4800
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem read_all {I R V : Type} [Fintype V] [Nonempty V] {u : ℕ}
    (s : Finset R) (f : (I ⊕ R → V) → Fin u → ℝ)
    (ok : ∀ T, IsSelection (f T))
    (reads : ∀ T T', (∀ r ∈ s, T (.inr r) = T' (.inr r)) → f T = f T') :
    Mix 0 s.card f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let T₀ : I ⊕ R → V := Classical.arbitrary _
    refine ⟨Unit, inferInstance, GHS25.Selector.Shift.Law.uniform Unit,
      fun _ => Tree.done (f T₀) (ok T₀), ?_⟩
    intro T i
    rw [reads T T₀ (by simp)]
    exact E_const _ _
  | @insert r s hr ih =>
    let g := fun v : V => fun T : I ⊕ R → V => f (Function.update T (.inr r) v)
    have h (v : V) : Mix 0 s.card (g v) := by
      apply ih _ (fun _ => ok _)
      intro T T' hT
      apply reads
      intro j hj
      rcases Finset.mem_insert.mp hj with eq | mem
      · subst j
        simp
      · have hn : j ≠ r := by intro e; exact hr (e ▸ mem)
        simpa only [Function.update_of_ne (show (Sum.inr j : I ⊕ R) ≠ .inr r from
          fun e => hn (Sum.inr.inj e))] using hT j mem
    rw [Finset.card_insert_of_notMem hr]
    simpa only [g, Function.update_eq_self] using Mix.localEnc r h

private theorem avg_selection {X : Type} [Fintype X] [Nonempty X] {u : ℕ}
    (f : X → Fin u → ℝ) (h : ∀ x, IsSelection (f x)) :
    IsSelection (fun i => mean fun x => f x i) := by
  constructor
  · intro i
    apply (mean_const (X:=X) 0).symm.trans_le
    exact mean_le _ _ fun x => (h x).nonneg i
  · have total := (mean_le (fun x => ∑ i, f x i) (fun _ => 1) (fun x => (h x).total)).trans_eq
      (mean_const _)
    simp only [mean, ← Finset.sum_div]
    rw [Finset.sum_comm]
    exact total

variable {p : Profile} {u : ℕ} (w : Weight p u)
    (val : ∀ T pk g fb, IsSelection (w T pk g fb))
    (pub : ∀ T T' pk g fb i, T .enc = T' .enc → w T pk g fb i = w T' pk g fb i)

include val in
private theorem selPublic_valid (T : RawTable p) (pk : Fin u → Pub p) :
    IsSelection (selPublic w T pk) :=
  avg_selection (fun fb i => mean fun g => w (unpack p T) pk g fb i)
    (fun fb => avg_selection (fun g => w (unpack p T) pk g fb) fun g => val _ _ g fb)

private theorem avg_valid {I R V PK : Type} [Fintype I] [Fintype R] [Fintype V] [Nonempty V]
    (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ)
    (ok : ∀ T pk, IsSelection (f T pk)) (pk : Fin u → PK) :
    IsSelection (averagedVisits f pk) := by
  unfold averagedVisits
  exact avg_selection (fun T => f T pk) fun T => ok T pk

include val in
theorem sel_valid (pk : Fin u → Pub p) : IsSelection (averagedVisits (selPublic w) pk) :=
  avg_valid (selPublic w) (selPublic_valid w val) pk

include val pub in
private theorem selPublic_mix (pk : Fin u → Pub p) :
    Mix 0 (Fintype.card (Seed p)) (fun T => selPublic w T pk) := by
  rw [← Finset.card_univ]
  apply read_all _ _ (fun T => selPublic_valid w val T pk)
  intro T T' agree
  have ht : unpack p T .enc = unpack p T' .enc := funext fun r =>
    congrArg Prod.snd (agree r (Finset.mem_univ _))
  funext i
  exact congrArg mean (funext fun fb => congrArg mean (funext fun g =>
    pub _ _ pk g fb i ht))

include val pub in
theorem sel_transfer (base : Ietf.Primitives) (fit : Fin u ↪ Seed p) :
    tableScore (displayed p base) (bufferBad p) (selPublic w) ≤
      freshScore (displayed p base) (bufferRate p) (selPublic w) + selCorrection p u :=
  (transfer_visits (displayed p base) (selPublic w) (bufferNoise p u) fit
    (selPublic_mix w val pub)).2

end
end Frodo.Security.SeedOnly.Wire
