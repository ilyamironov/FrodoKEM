import SecurityProofs.Figure5.ResidualDec
import SecurityProofs.Figure5.WeightVisits
import Batteries.Tactic.OpenPrivate

/-!
Couple the secret-key experiment to the public trial. A public read fixes
its coins in both experiments. A challenge fixes its coins only in the
secret-key experiment. A rejected ciphertext fixes no additional coins.
All estimates average over the whole unused table, even after earlier
decapsulation checks. Charge the failure rate of the public address on
the public path, including continuations that could fail in the real game.
-/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section

variable {u : ℕ} {M S R C : Type}

private theorem average_branch {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (f g : X → Y → ℝ) (e : ℝ)
    (h : ∀ y, mean (fun x => f x y) ≤ mean (fun x => g x y) + e) :
    mean (fun x => mean (f x)) ≤ mean (fun x => mean (g x)) + e := by
  rw [mean_comm f, mean_comm g, ← mean_add_const]
  exact mean_le _ _ h

private theorem fixed_coin (b : Finset Bits) (known : Bits → R) (s : Finset Bits) (x : Bits)
    (old : x ∈ b → x ∈ s) (t : b → R) :
    frozen b known s t x = known x ∧ frozen b known s t = frozen b known (insert x s) t := by
  have h : frozen b known s t x = known x := by
    by_cases hx : x ∈ b
    · simp [frozen,old hx]
    · simp [frozen,extend,hx]
  refine ⟨h, ?_⟩
  funext y
  by_cases he : y = x
  · subst y; rw [h]; simp [frozen]
  · simp [frozen,he]

private theorem fresh_outside (b : Finset Bits) (known : Bits → R) (s : Finset Bits) (x : Bits)
    (hx : x ∈ b) (hs : x ∉ s) (v : R) (t : b → R) :
    frozen b (Function.update known x v) s t = frozen b known s t := by
  funext y
  by_cases he : y = x
  · subst y; simp [frozen,extend,hx,hs]
  · simp [frozen,extend,he]

private theorem clean_outside (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (known : Bits → R) (seen : Finset Bits) (hc : Clean row enc dec known seen)
    (x : Bits) (hs : x ∉ seen) (v : R) :
    Clean row enc dec (Function.update known x v) seen := by
  intro i m s h
  have ne : row i m s ≠ x := fun e => hs (e ▸ h)
  rw [Function.update_of_ne ne]
  exact hc i m s h

variable [Fintype R] [Nonempty R]

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling in
private theorem fresh_coin (b : Finset Bits) (known : Bits → R) (s : Finset Bits) (x : Bits)
    (hx : x ∈ b) (hs : x ∉ s) (f : R → (Bits → R) → ℝ) :
    mean (fun t : b → R => f (frozen b known s t x) (frozen b known s t)) =
      mean (fun v => mean (fun t : b → R =>
        f v (frozen b (Function.update known x v) (insert x s) t))) := by
  let i : b := ⟨x,hx⟩
  have coin (t : b → R) : frozen b known s t x = t i := by simp [frozen,extend,hx,hs,i]
  have same (t : b → R) (v : R) :
      frozen b known s (Function.update t i v) =
      frozen b (Function.update known x v) (insert x s) t := by
    funext y
    by_cases eq : y = x
    · subst y; simp [frozen,extend,hx,hs,i]
    · by_cases hy : y ∈ b
      · have ne : (⟨y,hy⟩ : b) ≠ i := fun e => eq (congrArg Subtype.val e)
        simp [frozen,extend,hy,eq,ne]
      · simp [frozen,extend,hy,eq]
  simp_rw [coin]
  refine (DeferredSampling.resample i (fun t v => f v (frozen b known s t))).trans ?_
  simp_rw [same]

/-- A fresh public address can be a valid encoding for at most one user,
message and salt. Malformed inputs cannot introduce a decryption failure. -/
private theorem dirty_bound (row : Row u M S)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (enc : Enc u M R C) (dec : Fin u → C → M) (known : Bits → R) (seen : Finset Bits)
    (hc : Clean row enc dec known seen) (x : Bits) (hs : x ∉ seen)
    (rate : Fin u → ℝ) (hδ : ∀ i, 0 ≤ rate i)
    (fail : ∀ i m, mean (fun r => if dec i (enc i m r) ≠ m then (1:ℝ) else 0) ≤ rate i) :
    mean (fun v => if Clean row enc dec (Function.update known x v) (insert x seen)
                    then (0:ℝ) else 1) ≤ ownerCost rate row x := by
  by_cases valid : ∃ i m s, row i m s = x
  · obtain ⟨i,m,s,rfl⟩ := valid
    rw [ownerCost_of_row rate row inj i m s]
    refine le_trans (mean_le _ _ ?_) (fail i m)
    intro v
    by_cases good : dec i (enc i m v) = m
    · have hc' : Clean row enc dec (Function.update known (row i m s) v)
          (insert (row i m s) seen) := by
        intro j n t ht
        rcases Finset.mem_insert.mp ht with he | hold
        · obtain ⟨rfl,rfl,rfl⟩ := inj j n t i m s he
          simpa using good
        · exact clean_outside row enc dec known seen hc _ hs v j n t hold
      simp [hc',good]
    · rw [ite_eq_left good]; split <;> norm_num
  · have safe (v : R) : Clean row enc dec (Function.update known x v) (insert x seen) := by
      intro i m s h
      rcases Finset.mem_insert.mp h with he | hold
      · exact (valid ⟨i,m,s,he⟩).elim
      · exact clean_outside row enc dec known seen hc _ hs v i m s hold
    simp only [safe,ite_true,mean_const]
    exact ownerCost_nn rate row x hδ

variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]

private theorem avg_nonneg {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  (mean_const 0).symm.trans_le (mean_le _ _ h)

private def Coupled (rate : Fin u → ℝ) (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (dummy : M) (b : Finset Bits) (a : Flow u C S R) (known : Bits → R)
    (hid seen : Finset Bits) (e : ℝ) : Prop :=
  mean (fun t : b → R => actual row enc dec (frozen b known (hid ∪ seen) t) a hid seen) ≤
    mean (fun t : b → R => trial row enc (frozen b known seen t) dummy true a hid seen +
      reward rate row enc (frozen b known seen t) a seen) + e

/-- On an unqueried, nonrepeated challenge row the private table coin
has the law of the independent encryption coins in the CPA trial. -/
private theorem issue_link (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (dummy : M) (b : Finset Bits) (cover : ∀ i m s, row i m s ∈ b)
    (known : Bits → R) (hid seen : Finset Bits)
    (hc : Clean row enc dec known seen) (hs : Disjoint hid seen)
    (i : Fin u) (next : C × S → Flow u C S R) (e : ℝ) (he : 0 ≤ e)
    (rate : Fin u → ℝ) (hδ : ∀ i, 0 ≤ rate i)
    (ih : ∀ z base hidden, Clean row enc dec base seen → Disjoint hidden seen →
      Coupled rate row enc dec dummy b (next z) base hidden seen e) :
    Coupled rate row enc dec dummy b (.issue i next) known hid seen e := by
  simp only [Coupled,actual,trial,reward,ite_true,← mean_add_pointwise]
  apply average_branch
  intro m
  apply average_branch
  intro s
  let x := row i m s
  by_cases hit : row i m s ∈ seen ∨ row i m s ∈ hid
  · simp only [ite_eq_left hit]
    apply le_trans _ (le_add_of_nonneg_right he)
    exact mean_le _ _ fun _ => le_add_of_nonneg_right
      (avg_nonneg fun _ => reward_nn rate _ _ _ _ _ hδ)
  simp only [ite_eq_right hit,← mean_add_pointwise]
  obtain ⟨unseen,unhid⟩ := not_or.mp hit
  have fresh : x ∉ hid ∪ seen := by simp [x,unseen,unhid]
  rw [fresh_coin b known (hid ∪ seen) x (cover i m s) fresh
        (fun v coins => actual row enc dec coins (next (enc i m v,s)) (insert x hid) seen),
      mean_comm (fun t v => trial row enc (frozen b known seen t) dummy true
        (next (enc i m v,s)) (insert x hid) seen +
        reward rate row enc (frozen b known seen t) (next (enc i m v,s)) seen), ← mean_add_const]
  apply mean_le
  intro v
  have dis : Disjoint (insert x hid) seen := by simp [x,unseen,hs]
  have step := ih (enc i m v,s) _ _ (clean_outside row enc dec known seen hc x unseen v) dis
  simpa only [Coupled,Finset.insert_union,fresh_outside b known seen x (cover i m s) unseen v]
    using step

/-- Charge each read at its public owner's rate. Only a new, valid
address can introduce a decryption error. -/
private theorem read_link (row : Row u M S)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (enc : Enc u M R C) (dec : Fin u → C → M) (dummy : M)
    (b : Finset Bits) (cover : ∀ i m s, row i m s ∈ b)
    (known : Bits → R) (hid seen : Finset Bits)
    (hc : Clean row enc dec known seen) (hs : Disjoint hid seen)
    (x : Bits) (next : R → Flow u C S R) (e : ℝ) (he : 0 ≤ e)
    (rate : Fin u → ℝ) (hδ : ∀ i, 0 ≤ rate i)
    (fail : ∀ i m, mean (fun r => if dec i (enc i m r) ≠ m then (1:ℝ) else 0) ≤ rate i)
    (ih : ∀ v base, Clean row enc dec base (insert x seen) → Disjoint hid (insert x seen) →
      Coupled rate row enc dec dummy b (next v) base hid (insert x seen) e) :
    Coupled rate row enc dec dummy b (.read x next) known hid seen e := by
  simp only [Coupled,actual,trial]
  by_cases hh : x ∈ hid
  · simp only [ite_eq_left hh]
    apply le_trans _ (le_add_of_nonneg_right he)
    exact mean_le _ _ fun _ => le_add_of_nonneg_right (reward_nn rate _ _ _ _ _ hδ)
  simp only [ite_eq_right hh,reward,add_comm (ownerCost rate row x),← add_assoc]
  rw [mean_add_const,add_right_comm _ (ownerCost rate row x) e]
  have dis : Disjoint hid (insert x seen) := by simp [hh,hs]
  by_cases fresh : x ∈ b ∧ x ∉ seen
  · obtain ⟨hx,unseen⟩ := fresh
    have hu : x ∉ hid ∪ seen := by simp [hh,unseen]
    rw [fresh_coin b known (hid ∪ seen) x hx hu
          (fun v coins => actual row enc dec coins (next v) hid (insert x seen)),
        fresh_coin b known seen x hx unseen
          (fun v coins => trial row enc coins dummy true (next v) hid (insert x seen) +
            reward rate row enc coins (next v) (insert x seen))]
    refine le_trans ?_ (add_le_add le_rfl
      (dirty_bound row inj enc dec known seen hc x unseen rate hδ fail))
    rw [← mean_add_const,← mean_add_pointwise]
    apply mean_le
    intro v
    split
    next safe =>
      rw [add_zero]
      simpa only [Coupled,Finset.union_insert] using ih v _ safe dis
    · apply le_trans (b := 1)
      · exact (mean_le _ _ fun _ => actual_le_one ..).trans_eq (mean_const 1)
      · exact le_add_of_nonneg_left (add_nonneg
          (avg_nonneg fun _ => add_nonneg (trial_nn ..) (reward_nn rate _ _ _ _ _ hδ)) he)
  · have old (h : x ∈ b) : x ∈ seen := by
      by_contra hn
      exact fresh ⟨h,hn⟩
    have hc' : Clean row enc dec known (insert x seen) := by
      intro i m s h
      apply hc
      rcases Finset.mem_insert.mp h with he | hold
      · rw [he]; exact old (he ▸ cover i m s)
      · exact hold
    have real := fixed_coin b known (hid ∪ seen) x (fun h => Finset.mem_union_right _ (old h))
    have sim := fixed_coin b known seen x old
    simp_rw [fun t => (real t).1, fun t => (sim t).1, fun t => (real t).2, fun t => (sim t).2]
    apply le_trans _ (le_add_of_nonneg_right (ownerCost_nn rate row x hδ))
    simpa only [Coupled,Finset.union_insert] using ih (known x) known hc' dis

private theorem couple_aux (row : Row u M S)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (enc : Enc u M R C) (dec : Fin u → C → M) (dummy : M)
    (b : Finset Bits) (cover : ∀ i m s, row i m s ∈ b)
    (N g d : ℕ) (a : Flow u C S R) (legal : Fits a N g d)
    (rate : Fin u → ℝ) (α : ℝ) (hδ : ∀ i, 0 ≤ rate i) (hα : 0 ≤ α)
    (fail : ∀ i m, mean (fun r => if dec i (enc i m r) ≠ m then (1:ℝ) else 0) ≤ rate i)
    (atom : ∀ i m c, mean (fun r => if c = enc i m r then (1:ℝ) else 0) ≤ α)
    (known : Bits → R) (hid seen : Finset Bits)
    (hc : Clean row enc dec known seen) (hs : Disjoint hid seen) :
    Coupled rate row enc dec dummy b a known hid seen ((d:ℝ)*α) := by
  induction a generalizing N g d known hid seen with
  | stop =>
    simp only [Coupled,actual,trial,reward,mean_const,zero_add]
    positivity
  | draw X next ih =>
    simp only [Coupled,actual,trial,reward,← mean_add_pointwise]
    apply average_branch
    intro v
    exact ih v N g d (legal v) known hid seen hc hs
  | read x next ih =>
    obtain ⟨_,tail⟩ := legal
    apply read_link row inj enc dec dummy b cover known hid seen hc hs x next _
      (by positivity) rate hδ fail
    intro v base good dis
    exact ih v N (g-1) d (tail v) base hid (insert x seen) good dis
  | issue i next ih =>
    obtain ⟨_,tail⟩ := legal
    apply issue_link row enc dec dummy b cover known hid seen hc hs i next _ (by positivity) rate hδ
    intro z base hidden good dis
    exact ih z (N-1) g d (tail z) base hidden seen good dis
  | dec i ct next ih =>
    obtain ⟨pos,tail⟩ := legal
    have pay : (d:ℝ)*α = ((d-1:ℕ):ℝ)*α + α := by
      rw [Nat.cast_sub pos,Nat.cast_one]
      ring
    unfold Coupled
    rw [pay,← add_assoc]
    simp only [reward]
    apply dec_le row enc dec dummy b cover known hid seen hc hs i ct next _ α hα atom
      (fun t v => reward rate row enc (frozen b known seen t) (next v) seen)
    intro v
    exact ih v N g (d-1) (tail v) known hid seen hc hs

/-- Bound the correctness charge by the sum of per-user rates along
the public simulation. Selection does not use the secret-key checks. -/
theorem couple_weighted (row : Row u M S)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (enc : Enc u M R C) (dec : Fin u → C → M) (dummy : M)
    (b : Finset Bits) (cover : ∀ i m s, row i m s ∈ b) (outside : Bits → R)
    (N g d : ℕ) (a : Flow u C S R) (legal : Fits a N g d)
    (rate : Fin u → ℝ) (α : ℝ) (hδ : ∀ i, 0 ≤ rate i) (hα : 0 ≤ α)
    (fail : ∀ i m, mean (fun r => if dec i (enc i m r) ≠ m then (1:ℝ) else 0) ≤ rate i)
    (atom : ∀ i m c, mean (fun r => if c = enc i m r then (1:ℝ) else 0) ≤ α) :
    mean (fun t : b → R => actual row enc dec (extend b outside t) a ∅ ∅) ≤
      mean (fun t : b → R => trial row enc (extend b outside t) dummy true a ∅ ∅ +
        reward rate row enc (extend b outside t) a ∅) + (d:ℝ)*α := by
  have start := couple_aux row inj enc dec dummy b cover N g d a legal rate α hδ hα fail atom
    outside ∅ ∅ (by simp [Clean]) (by simp)
  have empty (t : b → R) : frozen b outside ∅ t = extend b outside t := by
    funext x
    simp [frozen]
  simpa only [Coupled,Finset.empty_union,empty] using start

/-- The real exposure probability is at most the public CPA trial's
success probability plus one correctness charge per public derivation
query and one ciphertext point-mass charge per decapsulation. -/
theorem couple (row : Row u M S)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (enc : Enc u M R C) (dec : Fin u → C → M) (dummy : M)
    (b : Finset Bits) (cover : ∀ i m s, row i m s ∈ b) (outside : Bits → R)
    (N g d : ℕ) (a : Flow u C S R) (legal : Fits a N g d)
    (δ α : ℝ) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (fail : ∀ i m, mean (fun r => if dec i (enc i m r) ≠ m then (1:ℝ) else 0) ≤ δ)
    (atom : ∀ i m c, mean (fun r => if c = enc i m r then (1:ℝ) else 0) ≤ α) :
    mean (fun t : b → R => actual row enc dec (extend b outside t) a ∅ ∅) ≤
      mean (fun t : b → R => trial row enc (extend b outside t) dummy true a ∅ ∅) +
      ((g:ℝ)*δ + (d:ℝ)*α) := by
  have step := couple_weighted row inj enc dec dummy b cover outside N g d a legal
    (fun _ => δ) α (fun _ => hδ) hα fail atom
  apply step.trans
  rw [← add_assoc]
  apply add_le_add _ le_rfl
  rw [← mean_add_const]
  exact mean_le _ _ fun _ => add_le_add le_rfl
    (reward_le (fun _ => δ) _ _ _ _ _ legal hδ (fun _ => le_rfl))

end
end Frodo.Security.Figure5Matching
