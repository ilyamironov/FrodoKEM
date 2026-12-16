import SecurityProofs.Figure5.MatchingCount
import SecurityProofs.Figure5.ResidualTree

/-! A final-hash read can match an issued address before a read of its
derivation row only by guessing the prekey at the matching ciphertext.
Reuse the unread-row bound for these guesses. The only other event is a
read of a challenge derivation row, in either chronological order. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open private Figure5Matching.unread_nn from SecurityProofs.Figure5.MatchingCount
open scoped Classical
noncomputable section

variable {C S K : Type}

/-- Invalid final-hash inputs cannot match. A valid one specifies at most
one guess, including for a raw public query unrelated to decapsulation. -/
private def guess (enc : C × S → K → Bits) (x : Bits) (tail : Tree C S K) : Tree C S K :=
  if h : ∃ p : (C × S) × K, enc p.1 p.2 = x then
    .reject h.choose.1 h.choose.2 tail
  else tail

private def guesses (full : Bool) (enc : C × S → K → Bits) : Tree C S K → Tree C S K
  | .stop => .stop
  | @Tree.draw _ _ _ X _ _ next => .draw X fun v => guesses full enc (next v)
  | .read x next => .read x fun v => guesses full enc (next v)
  | .issue row next => .issue row fun s => guesses full enc (next s)
  | .ordinary x next => guess enc x (guesses full enc next)
  | .reject ct fb next =>
      if full then guess enc (enc ct fb) (guesses full enc next) else guesses full enc next

private theorem guess_good (enc : C × S → K → Bits) (x : Bits) (tail : Tree C S K)
    (b : Finset Bits) (n q : ℕ) (pos : 0 < q)
    (leg : ∀ r, q - 1 ≤ r → Good b tail n r) : Good b (guess enc x tail) n q := by
  unfold guess
  split
  · exact ⟨pos, leg _ le_rfl⟩
  · exact leg _ (Nat.sub_le ..)

private theorem guesses_good (full : Bool) (enc : C × S → K → Bits)
    (b : Finset Bits) (a : Tree C S K) (n q r : ℕ)
    (legal : FinalBudget full b a n q) (le : q ≤ r) : Good b (guesses full enc a) n r := by
  induction a generalizing n q r with
  | stop => trivial
  | draw _ next ih => exact fun v => ih v _ _ _ (legal v) le
  | read _ next ih => exact fun v => ih v _ _ _ (legal v) le
  | issue row next ih =>
    obtain ⟨pos, tail⟩ := legal
    exact ⟨pos, fun s => ⟨(tail s).1, ih s _ _ _ (tail s).2 le⟩⟩
  | ordinary x next ih =>
    obtain ⟨pos, tail⟩ := legal
    apply guess_good _ _ _ _ _ _ (pos.trans_le le)
    exact fun v h => ih _ _ _ tail (le_trans (Nat.sub_le_sub_right le 1) h)
  | reject ct fb next ih =>
    simp only [FinalBudget] at legal
    simp only [guesses]
    by_cases ha : full = true
    · rw [ite_eq_left ha] at legal ⊢
      obtain ⟨pos, tail⟩ := legal
      apply guess_good _ _ _ _ _ _ (pos.trans_le le)
      exact fun v h => ih _ _ _ tail (le_trans (Nat.sub_le_sub_right le 1) h)
    · rw [ite_eq_right ha] at legal ⊢
      exact ih _ _ _ legal le

variable [Fintype S] [Nonempty S]

private theorem score_upper (full : Bool) (enc : C × S → K → Bits)
    (k : Bits → K) (a : Tree C S K) (log : List (Entry C S)) (seen : Finset Bits) :
    score enc full k a log seen ≤ 1 := by
  have avg {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} (h : ∀ x, f x ≤ 1) :
      mean f ≤ 1 := (mean_le _ _ h).trans_eq (mean_const _)
  induction a generalizing log seen with
  | stop => exact zero_le_one
  | draw _ next ih => exact avg fun v => ih v _ _
  | read x next ih => exact ih _ _ _
  | issue row next ih => exact avg fun s => ih s _ _
  | ordinary _ next ih | reject _ _ next ih =>
    simp only [score]
    split_ifs <;> first | exact le_rfl | exact ih _ _

private theorem risk_nn (k : Bits → K) (a : Tree C S K) (issued seen : Finset Bits) :
    0 ≤ readRisk k a issued seen := by
  have avg {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
      0 ≤ mean f := (mean_const (X:=X) 0).symm.trans_le (mean_le _ _ h)
  induction a generalizing issued seen with
  | stop => exact le_rfl
  | draw _ next ih => exact avg fun v => ih v _ _
  | read x next ih =>
    simp only [readRisk]
    split
    · exact zero_le_one
    · exact ih _ _ _
  | issue row next ih =>
    simp only [readRisk]
    apply avg
    intro s
    split
    · exact zero_le_one
    · exact ih _ _ _
  | ordinary _ next ih | reject _ _ next ih => exact ih _ _

variable [DecidableEq C] [DecidableEq S]

omit [Nonempty S] in
private theorem guess_eq (enc : C × S → K → Bits)
    (binding : ∀ a v c w, enc a v = enc c w → a = c ∧ v = w)
    (k : Bits → K) (x : Bits) (tail : Tree C S K) (log : List (Entry C S)) (seen : Finset Bits)
    (fresh : ∀ e ∈ log, e.2 ∉ seen) :
    unread k (guess enc x tail) log seen =
      if x ∈ addresses enc k log then 1 else unread k tail log seen := by
  unfold guess
  split
  next h =>
    have hx : enc h.choose.1 h.choose.2 = x := h.choose_spec
    have iff : (∃ e ∈ candidates h.choose.1 seen log, k e.2 = h.choose.2) ↔
        x ∈ addresses enc k log := by
      simp only [candidates, List.mem_filter, decide_eq_true_eq, addresses, List.mem_toFinset,
        List.mem_map]
      constructor
      · rintro ⟨e, ⟨he, eq, _⟩, hk⟩
        exact ⟨e, he, by rw [eq, hk, hx]⟩
      · rintro ⟨e, he, eq⟩
        obtain ⟨ec, ek⟩ := binding _ _ _ _ (eq.trans hx.symm)
        exact ⟨e, ⟨he, ec, fresh e he⟩, ek⟩
    simp only [unread, iff]
  next h =>
    have miss : x ∉ addresses enc k log := by
      simp only [addresses, List.mem_toFinset, List.mem_map]
      rintro ⟨e, _, eq⟩
      exact h ⟨(e.1, k e.2), eq⟩
    rw [ite_eq_right miss]

/-- Until the first exposed challenge row, all entries of the challenge
log are eligible for the unread-row calculation, including duplicate rows. -/
private theorem cover (full : Bool) (enc : C × S → K → Bits)
    (binding : ∀ a v c w, enc a v = enc c w → a = c ∧ v = w)
    (k : Bits → K) (a : Tree C S K) (log : List (Entry C S)) (issued seen : Finset Bits)
    (ok : ∀ e ∈ log, e.2 ∈ issued ∧ e.2 ∉ seen) :
    score enc full k a log seen ≤
      readRisk k a issued seen + unread k (guesses full enc a) log seen := by
  have avg {X : Type} [Fintype X] {f g h : X → ℝ} (hf : ∀ x, f x ≤ g x + h x) :
      mean f ≤ mean g + mean h := (mean_le _ _ hf).trans_eq (mean_add_pointwise _ _)
  induction a generalizing log issued seen with
  | stop => simp [score, readRisk, guesses, unread]
  | draw _ next ih =>
    simp only [score, readRisk, guesses, unread]
    exact avg fun v => ih v _ _ _ ok
  | read x next ih =>
    simp only [score, readRisk, guesses, unread]
    split
    · exact le_add_of_le_of_nonneg (score_upper ..) (Figure5Matching.unread_nn ..)
    next hx =>
      apply ih _ _ _ _
      intro e he
      obtain ⟨h, hn⟩ := ok e he
      exact ⟨h, by simp [hn, show e.2 ≠ x from fun eq => hx (eq ▸ h)]⟩
  | issue row next ih =>
    simp only [score, readRisk, guesses, unread]
    apply avg
    intro s
    split
    · exact le_add_of_le_of_nonneg (score_upper ..) (Figure5Matching.unread_nn ..)
    next hx =>
      apply ih _ _ _ _
      rw [List.forall_mem_cons]
      exact ⟨⟨Finset.mem_insert_self .., hx⟩, fun e he =>
        ⟨Finset.mem_insert_of_mem (ok e he).1, (ok e he).2⟩⟩
  | ordinary x next ih =>
    simp only [score, readRisk, guesses]
    rw [guess_eq _ binding _ _ _ _ _ (fun e he => (ok e he).2)]
    split
    · exact le_add_of_nonneg_left (risk_nn ..)
    · exact ih _ _ _ ok
  | reject ct fb next ih =>
    simp only [score, readRisk, guesses]
    split
    · rw [guess_eq _ binding _ _ _ _ _ (fun e he => (ok e he).2)]
      split
      · exact le_add_of_nonneg_left (risk_nn ..)
      · exact ih _ _ _ ok
    · have empty : log.filter (fun e => decide (e.2 ∈ seen)) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun e he => (ok e he).2
      simpa [empty, addresses] using ih _ _ _ ok

/-- A common budget for all ordinary addresses and, if full, the selected
fallback inputs. The read term includes reads before and after issuance. -/
theorem residual_count [Fintype K] [Nonempty K]
    (full : Bool) (enc : C × S → K → Bits)
    (binding : ∀ a v c w, enc a v = enc c w → a = c ∧ v = w)
    (N q : ℕ) (b : Finset Bits) (a : Tree C S K) (legal : FinalBudget full b a N q)
    (outside : Bits → K) :
    mean (fun t : b → K => score enc full (extend b outside t) a [] ∅) ≤
      mean (fun t : b → K => readRisk (extend b outside t) a ∅ ∅) +
        (q : ℝ) * (1 + (N.choose 2 : ℝ) / Fintype.card S) / Fintype.card K := by
  have h := guesses_good full enc b a N q q legal le_rfl
  apply (mean_le _ _ (fun t => cover full enc binding (extend b outside t) a [] ∅ ∅ (by simp))).trans
  rw [mean_add_pointwise]
  exact add_le_add le_rfl (unread_bound N q b _ h outside)

end
end Frodo.Security.Figure5Matching
