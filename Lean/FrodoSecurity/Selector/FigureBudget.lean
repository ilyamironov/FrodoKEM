import Selector.FigureBudgetMix
import Selector.ClassicalBudget
import SecurityProofs.Figure5.WeightDefs

/-! Count accesses to the shared tagged expansion table for the actual
Figure 5 public selector. Store the expansion of each public G₂ seed at
its first use. A decapsulation can then answer by consulting the cache. -/
namespace Frodo.Security.Figure5Matching
open Games OracleSpec OracleComp Figure5Game DeferredSampling
open Figure5CrossReject (publicG₂)
open GHS (XBudget)
open GHS25.Selector.ClassicalAccess
open scoped Classical
open private Figure5Matching.slot_available from SecurityProofs.Figure5.ResidualCompile
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable {I R V PK SK C M S D K SS : Type} {u b g cap : ℕ}

private def agrees (coins : Bits → R) (seen : Finset Bits) (cache : R → V)
    (T : I ⊕ R → V) : Prop :=
  ∀ x ∈ seen, cache (coins x) = T (.inr (coins x))

private theorem agree_insert (coins : Bits → R) (seen : Finset Bits) (cache : R → V)
    (T : I ⊕ R → V) (ok : agrees coins seen cache T) (x : Bits) (v : V)
    (get : T (.inr (coins x)) = v) :
    agrees coins (insert x seen) (Function.update cache (coins x) v) T := by
  intro y hy
  by_cases same : coins y = coins x
  · rw [same,Function.update_self,get]
  rw [Function.update_of_ne same]
  exact ok y ((Finset.mem_insert.mp hy).resolve_left (fun e => same (congrArg coins e)))

/-- Equality of the entire matching predicate preserves even the choice
of witness made when there is more than one match. -/
private theorem reply_cache (row : Row u M S) (encrypt : Fin u → M → R → V → C)
    (coins : Bits → R) (seen : Finset Bits) (cache : R → V)
    (T : I ⊕ R → V) (ok : agrees coins seen cache T) (j : Fin u) (ct : C × S) :
    reply row (fun i m r => encrypt i m r (cache r)) coins seen j ct =
    reply row (fun i m r => encrypt i m r (T (.inr r))) coins seen j ct := by
  let pick := fun p : M → Prop =>
    if h : ∃ m, p m then some (row j (Classical.choose h) ct.2) else none
  apply congrArg pick
  funext m
  apply propext
  by_cases listed : row j m ct.2 ∈ seen
  · simp only [ok _ listed]
  · simp [listed]

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
  [Fintype V]

/-- At most one extra encryption-tag read for each remaining challenge
slot and one per public derivation call. -/
private theorem controller_plan (P : (I ⊕ R → V) → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (fb : Fin u → K) (pub : Fin u → PK) (coins : Bits → R)
    (encrypt : Fin u → M → R → V → C)
    (A : (I ⊕ R → V) → OracleComp (Source u D R K SS C S) Bool)
    (budget : XBudget publicG₂ b g A)
    (h : Hist u cap (C × S)) (seen : Finset Bits) (cache : R → V) :
    VisitsPlan b (u*cap - (∑ j, (h.entries j).length) + g) g (agrees coins seen cache)
      (fun T i => visits (tagged w digest pub) (fun j m r => encrypt j m r (T (.inr r)))
        coins (publicFlow (P T) w digest k finalHash pub fb (A T) h) seen i) := by
  induction budget generalizing h seen cache with
  | pure | failure =>
    exact VisitsPlan.zero
  | @lookup b g z next _ ih =>
    exact VisitsPlan.tagged z (fun v T i =>
      visits (tagged w digest pub) (fun j m r => encrypt j m r (T (.inr r)))
        coins (publicFlow (P T) w digest k finalHash pub fb (next v T) h) seen i)
      fun v => ih v h seen cache
  | @step b g i x next enough _ ih =>
    have step (T : I ⊕ R → V) :
        publicFlow (P T) w digest k finalHash pub fb
          (OracleComp.lift (query (spec := Source u D R K SS C S) i x) >>= fun y => next y T) h =
        publicFlowStep w digest k finalHash fb i x
          (fun y => publicFlow (P T) w digest k finalHash pub fb (next y T)) h := rfl
    simp only [step]
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · simp only [publicFlowStep, visits, reward]
      apply VisitsPlan.draw
      intro v
      exact ih v h seen cache
    · exact ih (digest x) h seen cache
    · cases g with
      | zero => exact absurd enough (by simp [publicG₂])
      | succ g =>
        simp only [publicFlowStep, visits, reward, ownerCost, Nat.add_succ]
        apply VisitsPlan.visit (owner (tagged w digest pub) x)
        refine VisitsPlan.localEnc (coins x) (fun _ T i =>
          visits (tagged w digest pub) (fun j m r => encrypt j m r (T (.inr r))) coins
            (publicFlow (P T) w digest k finalHash pub fb (next (coins x,k x) T) h)
            (insert x seen) i) ?_
        intro v
        apply (ih (coins x, k x) h (insert x seen) (Function.update cache (coins x) v)).congr
        · exact fun T ht => agree_insert coins seen cache T ht.1 x v ht.2
        · exact fun _ _ _ => rfl
    · exact ih (finalHash x) h seen cache
    · simp only [publicFlowStep]
      by_cases room : (h.entries x).length < cap
      · simp only [dite_eq_left room, visits, reward]
        have slots := Figure5Matching.slot_available h x room
        let N := u*cap - ∑ j, (h.entries j).length
        have capEq : N + g = (N-1 + g)+1 := by change 0 < N at slots; omega
        rw [capEq]
        apply VisitsPlan.draw
        intro m
        apply VisitsPlan.draw
        intro s
        apply VisitsPlan.draw
        intro r
        let ct := fun v : V => (encrypt x m r v,s)
        refine VisitsPlan.localEnc r (fun v T i => mean fun z : SS =>
          visits (tagged w digest pub) (fun j m r => encrypt j m r (T (.inr r))) coins
            (publicFlow (P T) w digest k finalHash pub fb (next (ct v,z) T)
              (h.record x (ct v) room)) seen i) ?_
        intro v
        apply VisitsPlan.draw
        intro z
        have tail := ih (ct v,z) (h.record x (ct v) room) seen cache
        rw [URepeated.record, ← Nat.sub_sub] at tail
        exact tail.congr (fun _ ht => ht.1) (fun _ _ _ => rfl)
      · simp only [dite_eq_right room, visits, reward]
        exact VisitsPlan.zero
    · obtain ⟨j,ct⟩ := x
      simp only [publicFlowStep]
      by_cases used : ct ∈ h.entries j
      · simp only [ite_eq_left used]
        exact ih none h seen cache
      · simp only [ite_eq_right used,visits,reward]
        let ans := reply (tagged w digest pub) (fun i m r => encrypt i m r (cache r)) coins seen j ct
        let v := ans.elim (fb j) k
        apply (ih (some (finalHash (encode w ct v))) h seen cache).congr (fun _ ht => ht)
        intro T ht i
        unfold v ans
        rw [reply_cache _ _ _ _ _ T ht]
        rfl

variable [Nonempty V]

theorem visits_mix (P : (I ⊕ R → V) → ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (cap : ℕ) (A : (I ⊕ R → V) → Attack u PK D R K SS C S)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (fb : Fin u → K) (pub : Fin u → PK) (coins : Bits → R)
    (encrypt : Fin u → M → R → V → C) (h : XBudget publicG₂ b g (fun T => A T pub)) :
    Mix b (u*cap+g) (fun T i =>
      visits (tagged w digest pub) (fun j m r => encrypt j m r (T (.inr r))) coins
        (controller (P T) w cap (A T) digest k finalHash fb pub) ∅ i / g) := by
  have plan := controller_plan P w digest k finalHash fb pub coins encrypt _ h
    (Hist.empty : Hist u cap (C × S)) ∅ (fun _ => Classical.choice (inferInstance : Nonempty V))
  simpa only [controller,Hist.empty,List.length_nil,Finset.sum_const_zero,Nat.sub_zero]
    using plan.finish (fun _ => by simp [agrees])

variable [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]

/-- The public selector is a mixture of bounded, adaptive lookup trees,
with coins independent of the expansion table. -/
theorem visitsAt_mix (P : (I ⊕ R → V) → ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (cap : ℕ) (A : (I ⊕ R → V) → Attack u PK D R K SS C S)
    (tape : Finset Bits) (pub : Fin u → PK)
    (encrypt : Fin u → M → R → V → C)
    (hen : ∀ T i m r, (P T).encrypt (pub i) m r = encrypt i m r (T (.inr r)))
    (h : XBudget publicG₂ b g (fun T => A T pub)) :
    Mix b (u*cap+g) (fun T i => visitsAt (P T) w u cap (A T) tape pub i / g) := by
  have eq : ∀ T, (fun i => (P T).encrypt (pub i)) =
      (fun i m r => encrypt i m r (T (.inr r))) := fun T => funext fun i => funext fun m =>
        funext fun r => hen T i m r
  have comm {X : Type} [Fintype X] (f : X → ℝ) : mean f / g = mean (fun x => f x / g) := by
    simp only [mean, ← Finset.sum_div, div_right_comm]
  simp only [visitsAt,comm,eq]
  apply mean_mix
  intro x
  by_cases distinct : Function.Injective (fun j => digestAt x (w.pk (pub j)))
  · simp only [ite_eq_left distinct]
    exact visits_mix P w cap A (digestAt x) (keyAt x) (finalAt x) x.2.2.2.1 pub
      (coinsAt x) encrypt h
  · simp only [ite_eq_right distinct,zero_div]
    exact Mix.zero

end
end Frodo.Security.Figure5Matching
