import SecurityProofs.Figure5.ResidualFlow
import SecurityProofs.Figure5.MatchingSalt

/-! In the dummy branch the challenge ciphertext reveals its salt but is
independent of its message. Average over all hidden messages, including
outcomes where the overlap monitor would already have stopped. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling MatchingSalt
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {M S X Y : Type} {u : ℕ}

private theorem address_mass [Fintype X] (a : X → Bits) (inj : Function.Injective a)
    (b : Finset Bits) :
    mean (fun x => if a x ∈ b then (1 : ℝ) else 0) ≤ (b.card : ℝ) / Fintype.card X := by
  have card : (Finset.univ.filter fun x => a x ∈ b).card ≤ b.card :=
    Finset.card_le_card_of_injOn a (fun _ h => (Finset.mem_filter.mp h).2) inj.injOn
  unfold mean
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

private theorem upper [Fintype X] [Nonempty X] (f : X → ℝ) (z : ℝ) (le : ∀ x, f x ≤ z) :
    mean f ≤ z :=
  (mean_le _ (fun _ => z) le).trans_eq (mean_const z)

variable [DecidableEq S]

/-- A hidden-address set depends on private message draws, indexed by Y.
Its size and each marginal hit probability suffice for every continuation. -/
private structure Margins (M : Type) [Fintype M] (salt : Bits → S) (past : List S)
    {Y : Type} [Fintype Y] (hidden : Y → Finset Bits) : Prop where
  card : ∀ y, (hidden y).card ≤ past.length
  hit : ∀ x, mean (fun y => if x ∈ hidden y then (1 : ℝ) else 0) ≤
    ((past.filter (fun s => decide (s = salt x))).length : ℝ) / Fintype.card M

variable [Fintype M] [Nonempty M]

private theorem extend_margins {salt : Bits → S} {past : List S} [Fintype Y] [Nonempty Y]
    {hidden : Y → Finset Bits} (h : Margins M salt past hidden)
    (s : S) (a : M → Bits) (inj : Function.Injective a) (hs : ∀ m, salt (a m) = s) :
    Margins M salt (s :: past) (fun z : Y × M => insert (a z.2) (hidden z.1)) := by
  constructor
  · intro z
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (h.card z.1) 1)
  · intro x
    rw [mean_prod]
    by_cases eq : s = salt x
    · have one := address_mass a inj {x}
      simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one] at one
      refine (mean_le _ (fun y => (if x ∈ hidden y then (1 : ℝ) else 0) +
          1 / Fintype.card M) ?_).trans ?_
      · intro y
        by_cases mem : x ∈ hidden y
        · simp [mem]
        · simpa [mem,eq_comm] using one
      · rw [mean_add_const]
        simpa [eq,add_div] using add_le_add (h.hit x) (le_refl (1 / (Fintype.card M : ℝ)))
    · have ne (m : M) : x ≠ a m := fun e => eq ((hs m).symm.trans (congrArg salt e.symm))
      simpa [ne,eq] using h.hit x

variable [Fintype S] [Nonempty S]

private def credit (M : Type) [Fintype M] (N G g : ℕ) (past : List S) : ℝ :=
  (g : ℝ) * potential N S past / Fintype.card M +
    (((N : ℝ) - past.length) * G + ((N.choose 2 : ℝ) - past.length.choose 2)) /
      ((Fintype.card M : ℝ) * Fintype.card S)

omit [DecidableEq S] in
private theorem credit_nn (N G g : ℕ) (past : List S) (le : past.length ≤ N) :
    0 ≤ credit M N G g past := by
  have c : (past.length.choose 2 : ℝ) ≤ N.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 le
  have n : (past.length : ℝ) ≤ N := by exact_mod_cast le
  have h := potential_nonneg N past le
  unfold credit
  positivity

omit [DecidableEq S] [Nonempty M] [Nonempty S] in
private theorem read_credit (N G g : ℕ) (past : List S) (pos : 0 < g) :
    potential N S past / Fintype.card M + credit M N G (g-1) past =
      credit M N G g past := by
  unfold credit
  rw [Nat.cast_sub pos,Nat.cast_one]
  ring

omit [DecidableEq S] [Nonempty M] in
private theorem issue_credit (N G g : ℕ) (past : List S) :
    ((G : ℝ) + past.length) / ((Fintype.card M : ℝ) * Fintype.card S) +
      mean (fun s => credit M N G g (s :: past)) = credit M N G g past := by
  have linear (f : S → ℝ) :
      mean (fun s => (g : ℝ) * f s / Fintype.card M) =
        (g : ℝ) * mean f / Fintype.card M := by
    unfold mean
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  simp only [credit, List.length_cons,Nat.choose_succ_succ past.length 1,Nat.choose_one_right,
    Nat.cast_add,Nat.cast_one]
  rw [mean_add_const,linear,step]
  ring

variable {C R : Type} [Fintype R] [Nonempty R]

private theorem avg_nn [Fintype X] [Nonempty X] (f : X → ℝ) (nn : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  (mean_const (X:=X) 0).symm.trans_le (mean_le _ _ nn)

omit [DecidableEq S] in
private theorem dummy_nn (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R) (dummy : M)
    (a : Flow u C S R) (hidden seen : Finset Bits) :
    0 ≤ trial row enc coins dummy false a hidden seen := by
  induction a generalizing hidden seen with
  | stop => exact le_rfl
  | draw X k ih => exact avg_nn _ fun v => ih v _ _
  | read x k ih =>
    rw [trial]
    split
    · exact zero_le_one
    · exact ih _ _ _
  | issue i k ih =>
    rw [trial]
    apply avg_nn
    intro m
    apply avg_nn
    intro s
    dsimp only
    split
    · exact zero_le_one
    · exact avg_nn _ fun r => ih _ _ _
  | dec i ct k ih => exact ih _ _ _

omit [DecidableEq S] [Nonempty M] [Nonempty S] in
/-- The new row can have appeared among public or hidden inputs. Conditional
on any previous hidden messages, the fresh pair is uniform on M × S. -/
private theorem issue_hit (a : M → S → Bits) (inj : ∀ m s n t, a m s = a n t → m = n ∧ s = t)
    (hidden seen : Finset Bits) (G k : ℕ) (hg : seen.card ≤ G) (hk : hidden.card ≤ k) :
    mean (fun m => mean (fun s => if a m s ∈ seen ∨ a m s ∈ hidden then (1 : ℝ) else 0)) ≤
      ((G : ℝ) + k) / ((Fintype.card M : ℝ) * Fintype.card S) := by
  have u : (seen ∪ hidden).card ≤ G+k :=
    (Finset.card_union_le ..).trans (Nat.add_le_add hg hk)
  have p := address_mass (fun z : M × S => a z.1 z.2)
    (fun _ _ e => Prod.ext (inj _ _ _ _ e).1 (inj _ _ _ _ e).2) (seen ∪ hidden)
  rw [mean_prod,Fintype.card_prod,Nat.cast_mul] at p
  simp only [Finset.mem_union] at p
  exact p.trans (div_le_div_of_nonneg_right (by exact_mod_cast u) (by positivity))

omit [DecidableEq S] [Nonempty M] in
private theorem issue_avg [Fintype Y] [Nonempty Y] (N G g : ℕ) (past : List S)
    (a : M → S → Bits) (inj : ∀ m s n t, a m s = a n t → m = n ∧ s = t)
    (hidden : Y → Finset Bits) (seen : Finset Bits) (hg : seen.card ≤ G)
    (hk : ∀ y, (hidden y).card ≤ past.length)
    (f : S → R → Finset Bits → ℝ) (nn : ∀ s r hid, 0 ≤ f s r hid)
    (tail : ∀ s r, mean (fun z : Y × M => f s r (insert (a z.2 s) (hidden z.1))) ≤
      credit M N G g (s :: past)) :
    mean (fun y => mean (fun m => mean (fun s =>
      if a m s ∈ seen ∨ a m s ∈ hidden y then 1
      else mean (fun r => f s r (insert (a m s) (hidden y)))))) ≤ credit M N G g past := by
  let hit := fun y m s => if a m s ∈ seen ∨ a m s ∈ hidden y then (1 : ℝ) else 0
  let future := fun (z : Y × M) s r => f s r (insert (a z.2 s) (hidden z.1))
  have cover : mean (fun y => mean (fun m => mean (fun s =>
      if a m s ∈ seen ∨ a m s ∈ hidden y then 1
      else mean (fun r => f s r (insert (a m s) (hidden y)))))) ≤
      mean (fun y => mean (fun m => mean (fun s => hit y m s + mean (future (y,m) s)))) := by
    apply mean_le
    intro y
    apply mean_le
    intro m
    apply mean_le
    intro s
    dsimp only [hit,future]
    split
    · exact le_add_of_nonneg_right (avg_nn _ fun r => nn _ _ _)
    · simp
  apply cover.trans
  simp_rw [mean_add_pointwise]
  rw [← issue_credit]
  apply add_le_add
  · exact upper _ _ fun y => issue_hit a inj _ _ _ _ hg (hk y)
  · have eq := mean_prod (fun z : Y × M => mean (fun s => mean (future z s)))
    rw [← eq,mean_comm]
    apply mean_le
    intro s
    rw [mean_comm]
    exact upper _ _ (tail s)

private theorem dummy_aux (row : Row u M S)
    (pair : ∀ i m s j n t, row i m s = row j n t → m = n ∧ s = t)
    (salt : Bits → S) (hs : ∀ i m s, salt (row i m s) = s)
    (enc : Enc u M R C) (coins : Bits → R) (dummy : M) (N G : ℕ)
    (a : Flow u C S R) (n g d : ℕ) (legal : Fits a n g d)
    (seen : Finset Bits) (past : List S)
    (space : past.length + n ≤ N) (queries : seen.card + g ≤ G)
    {Y : Type} [Fintype Y] [Nonempty Y] (hidden : Y → Finset Bits)
    (h : Margins M salt past hidden) :
    mean (fun y => trial row enc coins dummy false a (hidden y) seen) ≤ credit M N G g past := by
  induction a generalizing n g d seen past Y with
  | stop =>
    simp only [trial,mean_const]
    exact credit_nn _ _ _ _ (by omega)
  | draw X k ih =>
    simp only [trial]
    rw [mean_comm]
    exact upper _ _ fun v => ih v n g d (legal v) seen past space queries hidden h
  | read x k ih =>
    obtain ⟨pos,next⟩ := legal
    let f := fun y => trial row enc coins dummy false (k (coins x)) (hidden y) (insert x seen)
    simp only [trial]
    apply (mean_le _ (fun y => (if x ∈ hidden y then 1 else 0) + f y) ?_).trans
    · rw [mean_add_pointwise, ← read_credit N G g past pos]
      apply add_le_add
      · exact (h.hit x).trans (div_le_div_of_nonneg_right
          (dominates N past (by omega) (salt x)) (by positivity))
      · have := Finset.card_insert_le x seen
        exact ih _ n (g-1) d (next _) _ past space (by omega) hidden h
    · intro y
      split
      · exact le_add_of_nonneg_right (dummy_nn ..)
      · simp [f]
  | issue i k ih =>
    obtain ⟨pos,next⟩ := legal
    simp only [trial, Bool.false_eq_true, ite_false]
    refine issue_avg N G g past (row i) (fun m s n t => pair i m s i n t) hidden seen
      (by omega) h.card (fun s r z => trial row enc coins dummy false (k (enc i dummy r,s)) z seen)
      (fun _ _ _ => dummy_nn ..) ?_
    intro s r
    exact ih _ (n-1) g d (next _) seen (s :: past) (by simp; omega) queries _
      (extend_margins h s (fun m => row i m s)
        (fun m n e => (pair i m s i n s e).1) (fun m => hs i m s))
  | dec i ct k ih =>
    exact ih (reply row enc coins seen i ct) n g (d-1) (legal.2 _) seen past space queries hidden h

/-- Adaptive dummy-message overlap. The first term pays for public reads
of hidden rows, the second for an issuance at a public or hidden address. -/
theorem dummy_bound (row : Row u M S)
    (pair : ∀ i m s j n t, row i m s = row j n t → m = n ∧ s = t)
    (enc : Enc u M R C) (coins : Bits → R) (dummy : M) (N g d : ℕ)
    (a : Flow u C S R) (legal : Fits a N g d) :
    trial row enc coins dummy false a ∅ ∅ ≤
      (g : ℝ) * (1 + (N.choose 2 : ℝ) / Fintype.card S) / Fintype.card M +
      ((N : ℝ)*g + N.choose 2) / ((Fintype.card M : ℝ)*Fintype.card S) := by
  let salt := fun x => if h : ∃ z : Fin u × M × S, row z.1 z.2.1 z.2.2 = x then
    h.choose.2.2 else Classical.choice (inferInstance : Nonempty S)
  have hs (i : Fin u) (m : M) (s : S) : salt (row i m s) = s := by
    have ex : ∃ z : Fin u × M × S, row z.1 z.2.1 z.2.2 = row i m s := ⟨(i,m,s),rfl⟩
    simp only [salt,dite_eq_left ex]
    exact (pair _ _ _ _ _ _ ex.choose_spec).2
  have h : Margins M salt [] (fun _ : Unit => ∅) := by constructor <;> simp
  simpa [credit,initial] using dummy_aux row pair salt hs enc coins dummy N g a N g d legal
    ∅ [] (by simp) (by simp) _ h

end
end Frodo.Security.Figure5Matching
