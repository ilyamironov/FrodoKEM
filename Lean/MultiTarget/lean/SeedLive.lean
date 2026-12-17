import SeedPlay

/-! The honest compressed simulator agrees with the lowered Figure 5 strategy.
Refresh each independent message and salt at the instant its slot is requested. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open QuantumChallengeCell (emptyInit emptyInit_unit frame sampleFrame)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

open Finset
theorem erased {I : Finset (Slot u c)} {i j : Slot u c} (h : i ∈ I.erase j) :
    i ≠ j ∧ i ∈ I := mem_erase.mp h

theorem erased_card {I : Finset (Slot u c)} {j : Slot u c} (h : j ∈ I) :
    (I.erase j).card + 1 = I.card := card_erase_add_one h

set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

variable (T : Tables u D M S C M) (pk : Fin u → D) (salt : GHS5.Slot u c → S)
  (m : GHS5.Slot u c → M) (enc : D → M → R → C)

variable (dummy : GHS5.Slot u c → M) (b : Bool) (z : R)

theorem live_play (inj : Function.Injective pk) (a : Code u c D M S R C M Z) (l : History u C S) (v : Ket (D × M × S) R Z) :
    CPA.live enc pk z salt (T.hash,m,dummy) b ((lower T pk a l).toCPA pk l) v =
      play T pk enc dummy b z false (fun j => (m j,salt j)) a l v := by
  induction a generalizing l v with
  | done E =>
    rw [lower, Plan.toCPA, CPA.live, play]
    unfold QROM.acceptMass
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp
  | gate U a ih | pair _ _ ih | final _ _ ih =>
    rw [lower, Plan.toCPA, CPA.live, play]
    exact ih _ _
  | observe p a ih =>
    rw [lower, Plan.toCPA, CPA.live, play]
    exact sum_congr rfl fun x _ => ih x _ _
  | challenge j a ih =>
    rw [lower, Plan.toCPA, CPA.live, play]
    simp only [step, Bool.false_eq_true, ↓reduceIte, answer]
    exact sum_congr rfl fun y _ => ih _ _ _
  | decap i ct s a ih =>
    rw [lower, play]
    split
    · exact ih _ _ _
    next h =>
      have allow : ¬ Plan.forbidden true pk l i ct s := by
        rintro ⟨j,hj,eq⟩
        exact h ⟨j,hj,inj eq⟩
      rw [Plan.toCPA, ite_eq_right allow, CPA.live]
      apply sum_congr rfl
      intro x _
      cases x with
      | none => exact ih _ _ _
      | some x =>
        rw [CPA.live]
        exact ih _ _ _

theorem simulator_play (inj : Function.Injective pk) (a : Code u c D M S R C M Z) (ψ : State Z) :
    simulator T pk salt m dummy b enc z a ψ =
      play T pk enc dummy b z false (fun j => (m j,salt j)) a [] (emptyInit ψ) := by
  rw [simulator, CPA.run_live, live_play T pk salt m enc dummy b z inj]
  rfl

private theorem play_same (swap : Bool) (a : Code u c D M S R C M Z)
    {U : Finset (GHS5.Slot u c)} {g h d : ℕ} (cap : Bounded a U g h d)
    (t t' : GHS5.Slot u c → M × S) (same : ∀ j ∈ U, t j = t' j) (l : History u C S) (v : Ket (D × M × S) R Z) :
    play T pk enc dummy b z swap t a l v = play T pk enc dummy b z swap t' a l v := by
  induction a generalizing l v U g h d with
  | done => rfl
  | gate _ _ ih => rw [play, play, ih cap same]
  | pair _ _ ih | final _ _ ih => rw [play, play, ih cap.2 same]
  | observe p a ih =>
    rw [play,play]
    exact sum_congr rfl fun i _ => ih i (cap i) same _ _
  | challenge j a ih =>
    rw [play,play,same j cap.1]
    exact sum_congr rfl fun y _ => ih _ (cap.2 _) (fun i hi => same i (erased hi).2) _ _
  | decap i ct s a ih =>
    rw [play,play]
    split
    · exact ih _ (cap.2 _) same _ _
    · exact sum_congr rfl fun x _ => ih _ (cap.2 _) same _ _

theorem play_average [Nonempty S] (swap : Bool) (a : Code u c D M S R C M Z)
    {U : Finset (GHS5.Slot u c)} {g h d : ℕ} (cap : Bounded a U g h d)
    (l : History u C S) (v : Ket (D × M × S) R Z) :
    (∑ t : GHS5.Slot u c → M × S, play T pk enc dummy b z swap t a l v) /
      Fintype.card (GHS5.Slot u c → M × S) =
    roll T pk enc dummy b z swap a l v := by
  induction a generalizing l v U g h d with
  | done =>
    have nz : (Fintype.card (GHS5.Slot u c → M × S) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [roll,play,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ nz]
  | gate _ _ ih => simp only [roll,play,ih cap]
  | pair _ _ ih | final _ _ ih => simp only [roll,play,ih cap.2]
  | observe p a ih =>
    simp only [play,roll]
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun i _ => ih i (cap i) _ _
  | challenge j a ih =>
    rw [refresh j (fun t => play T pk enc dummy b z swap t (.challenge j a) l v),roll]
    apply congrArg (· / (Fintype.card (M × S) : ℝ))
    apply sum_congr rfl
    intro x _
    simp only [play,Function.update_self]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro y _
    let out := answer T pk enc dummy b j x y
    rw [← ih out (cap.2 out)]
    apply congrArg (· / (Fintype.card (GHS5.Slot u c → M × S) : ℝ))
    apply sum_congr rfl
    intro t _
    apply play_same T pk enc dummy b z swap _ (cap.2 out)
    intro i hi
    exact Function.update_of_ne (erased hi).1 _ _
  | decap i ct s a ih =>
    simp only [play,roll]
    by_cases hit : Plan.forbidden false pk l i ct s
    · simp only [ite_eq_left hit,ih _ (cap.2 _)]
    · simp only [ite_eq_right hit]
      rw [sum_comm,sum_div]
      exact sum_congr rfl fun x _ => ih _ (cap.2 _) _ _

end
end Frodo.Security.SeedOnly
