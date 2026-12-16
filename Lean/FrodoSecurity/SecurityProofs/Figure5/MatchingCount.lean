import SecurityProofs.Figure5.MatchingTree
import SecurityProofs.Figure5.MatchingSalt
import Batteries.Tactic.OpenPrivate

/-! Bound the extra stopping probability from rejected ciphertexts under
adaptive interleaving. A prekey is frozen only on an actual read, including
a successful decapsulation. No conditioning on the absence of earlier hits. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling MatchingSalt
open scoped Classical
noncomputable section

variable {C S K : Type}

/-- This is the count of actual matching ciphertexts whose prekey row has
not yet been read. Repeated rows are allowed. -/
def candidates [DecidableEq C] [DecidableEq S] (ct : C × S) (seen : Finset Bits)
    (log : List (Entry C S)) :=
  log.filter (fun e => decide (e.1 = ct ∧ e.2 ∉ seen))

private def hit (k : Bits → K) (fb : K) (xs : List (Entry C S)) : ℝ :=
  if ∃ e ∈ xs, k e.2 = fb then 1 else 0

private theorem hit_nn (k : Bits → K) (fb : K) (xs : List (Entry C S)) : 0 ≤ hit k fb xs := by
  unfold hit; split <;> norm_num

private def fill (b : Finset Bits) (seen : Finset Bits) (known : Bits → K) (t : b → K)
    (x : Bits) : K :=
  if h : x ∈ b then if x ∈ seen then known x else t ⟨x,h⟩ else known x

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling

variable [Fintype K] [Nonempty K]

/-- If the next operation reads an unexposed row, resample just this
coordinate and freeze it for the entire continuation. Repeat reads are free. -/
private theorem read_le (b seen : Finset Bits) (known : Bits → K) (x : Bits)
    (fn : K → (Bits → K) → ℝ) (z : ℝ)
    (step : ∀ v base, mean (fun t : b → K => fn v (fill b (insert x seen) base t)) ≤ z) :
    mean (fun t : b → K => fn (fill b seen known t x) (fill b seen known t)) ≤ z := by
  by_cases fresh : x ∈ b ∧ x ∉ seen
  · obtain ⟨hx,hs⟩ := fresh
    let i : b := ⟨x,hx⟩
    have same (t : b → K) (v : K) :
        fill b seen known (Function.update t i v) =
        fill b (insert x seen) (Function.update known x v) t := by
      funext y
      by_cases eq : y = x
      · subst y; simp [fill,hx,hs,i]
      · by_cases hy : y ∈ b
        · have ne : (⟨y,hy⟩ : b) ≠ i := fun e => eq (congrArg Subtype.val e)
          simp [fill,hy,eq,ne]
        · simp [fill,hy,eq]
    have h (t : b → K) : fill b seen known t x = t i := by simp [fill,hx,hs,i]
    simp_rw [h]
    apply (DeferredSampling.resample i (fun t v => fn v (fill b seen known t))).trans_le
    simp_rw [same]
    exact (mean_le _ (fun _ => z) fun v => step v _).trans_eq (mean_const z)
  · have same (t : b → K) : fill b seen known t = fill b (insert x seen) known t := by
      funext y
      by_cases e : y = x
      · subst y; by_cases h : x ∈ b
        · simp [fill,h,show x ∈ seen from by by_contra hn; exact fresh ⟨h,hn⟩]
        · simp [fill,h]
      · simp [fill,e]
    have h (t : b → K) : fill b seen known t x = known x := by
      rw [same]; unfold fill; split <;> simp
    simp_rw [h,same]
    exact step _ _

private theorem hit_bound (b seen : Finset Bits) (known : Bits → K) (fb : K)
    (xs : List (Entry C S)) (ok : ∀ e ∈ xs, e.2 ∈ b ∧ e.2 ∉ seen) :
    mean (fun t : b → K => hit (fill b seen known t) fb xs) ≤
      (xs.length : ℝ) / Fintype.card K := by
  induction xs with
  | nil => simp [hit]
  | cons e xs ih =>
    obtain ⟨hb,hn⟩ := ok e (by simp)
    let i : b := ⟨e.2,hb⟩
    have one : mean (fun t : b → K => if t i = fb then (1:ℝ) else 0) = 1 / Fintype.card K := by
      apply (DeferredSampling.resample i (fun _ v => if v = fb then (1:ℝ) else 0)).trans
      simp only [mean_const]
      simp [mean]
    have point (t : b → K) : hit (fill b seen known t) fb (e :: xs) ≤
        (if t i = fb then (1:ℝ) else 0) + hit (fill b seen known t) fb xs := by
      have h : fill b seen known t e.2 = t i := by simp [fill,hb,hn,i]
      by_cases he : t i = fb
      · rw [ite_eq_left he]; apply le_add_of_le_of_nonneg _ (hit_nn ..)
        unfold hit; split <;> norm_num
      · simp [hit,h,he]
    apply (mean_le _ _ point).trans
    rw [mean_add_pointwise,one,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (xs.length:ℝ),add_div]
    exact add_le_add le_rfl (ih fun a ha => ok a (List.mem_cons_of_mem _ ha))

variable [Fintype S] [Nonempty S]

variable [DecidableEq C] [DecidableEq S]

/-- Probability that at least one rejection hits an as-yet unread challenge row
with exactly this ciphertext. This observer continues through all other hits. -/
def unread (k : Bits → K) : Tree C S K → List (Entry C S) → Finset Bits → ℝ
  | .stop, _, _ => 0
  | @Tree.draw _ _ _ _X _ _ next, log, seen => mean fun v => unread k (next v) log seen
  | .read x next, log, seen => unread k (next (k x)) log (insert x seen)
  | .issue row next, log, seen => mean fun s =>
      unread k (next s) ((((row s).1,s),(row s).2) :: log) seen
  | .ordinary _ next, log, seen => unread k next log seen
  | .reject ct fb next, log, seen =>
      if ∃ e ∈ candidates ct seen log, k e.2 = fb then 1 else unread k next log seen

omit [Fintype K] [Nonempty K] in
private theorem unread_nn (k : Bits → K) (a : Tree C S K) (log : List (Entry C S)) (seen : Finset Bits) :
    0 ≤ unread k a log seen := by
  have avg {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
    (mean_const (X:=X) 0).symm.trans_le (mean_le _ _ h)
  induction a generalizing log seen with
  | stop => exact le_rfl
  | draw X next ih => simp only [unread]; exact avg fun x => ih x _ _
  | read x next ih => simp only [unread]; exact ih _ _ _
  | issue row next ih => simp only [unread]; exact avg fun x => ih x _ _
  | ordinary _ _ ih => exact ih _ _
  | reject _ _ _ ih =>
    simp only [unread]; split
    · norm_num
    · exact ih _ _

omit [Fintype K] [Nonempty K] in
/-- Wrong ciphertexts, including equal bodies with different salts, contribute
zero. Neither the prekeys nor the derivation inputs need to be distinct. -/
private theorem split_score (enc : C × S → K → Bits)
    (binding : ∀ a v c w, enc a v = enc c w → a = c ∧ v = w)
    (k : Bits → K) (a : Tree C S K) (log : List (Entry C S)) (seen : Finset Bits) :
    0 ≤ score enc false k a log seen ∧
    score enc true k a log seen ≤ score enc false k a log seen + unread k a log seen := by
  have avg {X : Type} [Fintype X] [Nonempty X] {f g h : X → ℝ}
      (hs : ∀ x, 0 ≤ f x ∧ g x ≤ f x + h x) :
      0 ≤ mean f ∧ mean g ≤ mean f + mean h :=
    ⟨(mean_const (X:=X) 0).symm.trans_le (mean_le _ _ fun x => (hs x).1),
      (mean_le _ _ fun x => (hs x).2).trans_eq (mean_add_pointwise _ _)⟩
  induction a generalizing log seen with
  | stop => simp [score,unread]
  | draw X next ih => simp only [score,unread]; exact avg fun x => ih x _ _
  | read x next ih => simp only [score,unread]; exact ih _ _ _
  | issue row next ih => simp only [score,unread]; exact avg fun x => ih x _ _
  | ordinary a next ih =>
    simp only [score,unread]; split
    · exact ⟨zero_le_one,le_add_of_nonneg_right (unread_nn ..)⟩
    · exact ih _ _
  | reject ct fb next ih =>
    specialize ih log seen
    simp only [score,unread,Bool.false_eq_true,↓reduceIte]
    by_cases hf : enc ct fb ∈ addresses enc k log
    · rw [ite_eq_left hf]
      split
      next =>
        refine ⟨zero_le_one,le_add_of_nonneg_right ?_⟩
        split
        · exact zero_le_one
        · exact unread_nn ..
      next hr =>
        have event : ∃ e ∈ candidates ct seen log, k e.2 = fb := by
          simp only [addresses,List.mem_toFinset,List.mem_map] at hf hr
          obtain ⟨e,he,eq⟩ := hf
          obtain ⟨ec,ek⟩ := binding _ _ _ _ eq
          have unseen : e.2 ∉ seen := fun hx =>
            hr ⟨e,List.mem_filter.mpr ⟨he,by simp [hx]⟩,eq⟩
          exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true ⟨ec,unseen⟩⟩,ek⟩
        rw [ite_eq_left event]
        exact ⟨ih.1,le_add_of_nonneg_left ih.1⟩
    · have miss : ¬ ∃ e ∈ candidates ct seen log, k e.2 = fb := by
        rintro ⟨e,he,hk⟩
        obtain ⟨hm,hc⟩ := List.mem_filter.mp he
        exact hf (by simp only [addresses,List.mem_toFinset,List.mem_map]
                     exact ⟨e,hm,by rw [(of_decide_eq_true hc).1,hk]⟩)
      rw [ite_eq_right hf,ite_eq_right miss]
      split
      next hr =>
        simp only [addresses,List.mem_toFinset,List.mem_map,List.mem_filter] at hr hf
        obtain ⟨e,he,eq⟩ := hr
        exact (hf ⟨e,he.1,eq⟩).elim
      · exact ih

private def salts (log : List (Entry C S)) := log.map (fun e => e.1.2)

omit [Nonempty S] in
private theorem candidates_le (ct : C × S) (seen : Finset Bits) (log : List (Entry C S))
    (N : ℕ) (h : log.length ≤ N) :
    ((candidates ct seen log).length : ℝ) ≤ potential N S (salts log) := by
  apply le_trans _ (dominates N (salts log) (by simpa [salts]) ct.2)
  suffices t : (candidates ct seen log).length ≤
      ((salts log).filter (fun s => decide (s = ct.2))).length by exact_mod_cast t
  clear h
  induction log with
  | nil => simp [salts,candidates]
  | cons e log ih =>
    simp only [candidates,salts,List.map_cons,List.filter_cons] at ih ⊢
    simp at ih
    by_cases eq : e.1 = ct
    · simp [eq]; split <;> try simp only [List.length_cons]
      all_goals omega
    · simp [eq]; split <;> try simp only [List.length_cons]
      all_goals omega

private def budget (N q : ℕ) (K : Type) [Fintype K] (log : List (Entry C S)) :=
  (q : ℝ) * potential N S (salts log) / Fintype.card K

omit [DecidableEq C] [DecidableEq S] in
private theorem budget_step (N q : ℕ) (K : Type) [Fintype K]
    (row : S → C × Bits) (log : List (Entry C S)) :
    mean (fun s => budget N q K ((((row s).1,s),(row s).2) :: log)) = budget N q K log := by
  have eq : ∀ f : S → ℝ, mean (fun s => (q:ℝ) * f s / Fintype.card K) =
      (q:ℝ) * mean f / Fintype.card K := by
    intro f
    simp only [mean, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  change mean (fun s => (q:ℝ) * potential N S (s :: salts log) / Fintype.card K) = _
  rw [eq (fun s => potential N S (s :: salts log)), MatchingSalt.step]; rfl

/-- Prefix invariant. Read rows retain their actual values. All other
coordinates are averaged jointly, including rows shared by many challenges. -/
private theorem bound_unread (N : ℕ) (b : Finset Bits) (a : Tree C S K) (log : List (Entry C S))
    (seen : Finset Bits) (known : Bits → K) (n q : ℕ)
    (legal : Good b a n q) (slots : log.length + n ≤ N)
    (inside : ∀ e ∈ log, e.2 ∈ b) :
    mean (fun t : b → K => unread (fill b seen known t) a log seen) ≤ budget N q K log := by
  induction a generalizing log seen known n q with
  | stop =>
    have h := potential_nonneg N (salts log) (by simp [salts]; omega)
    simp only [unread,mean_const,budget]
    positivity
  | draw X next ih =>
    simp only [unread]
    rw [mean_comm]
    apply le_trans _ (mean_const (X:=X) (budget N q K log)).le
    exact mean_le _ _ fun x => ih x log seen known n q (legal x) slots inside
  | read x next ih =>
    apply read_le b seen known x (fun v k => unread k (next v) log (insert x seen))
    exact fun v base => ih v log (insert x seen) base n q (legal v) slots inside
  | issue row next ih =>
    obtain ⟨room,tail⟩ := legal
    simp only [unread]
    rw [mean_comm]
    apply le_trans _ (budget_step N q K row log).le
    apply mean_le
    intro s
    refine ih s _ seen known (n-1) q (tail s).2 (by simp; omega) ?_
    simp only [List.forall_mem_cons]
    exact ⟨(tail s).1,inside⟩
  | ordinary _ next ih => exact ih log seen known n q legal slots inside
  | reject ct fb next ih =>
    obtain ⟨room,tail⟩ := legal
    have point (k : Bits → K) :
        unread k (.reject ct fb next) log seen ≤
          hit k fb (candidates ct seen log) + unread k next log seen := by
      simp only [unread,hit]
      split
      · exact le_add_of_nonneg_right (unread_nn ..)
      · exact le_add_of_nonneg_left le_rfl
    apply (mean_le _ _ (fun t : b → K => point (fill b seen known t))).trans
    rw [mean_add_pointwise]
    have ok : ∀ e ∈ candidates ct seen log, e.2 ∈ b ∧ e.2 ∉ seen := by
      intro e he
      obtain ⟨hm,hc⟩ := List.mem_filter.mp he
      exact ⟨inside e hm,(of_decide_eq_true hc).2⟩
    have risk := (hit_bound b seen known fb _ ok).trans
      (div_le_div_of_nonneg_right (candidates_le ct seen log N (by omega)) (by positivity))
    apply (add_le_add risk (ih log seen known n (q-1) tail slots inside)).trans_eq
    rw [budget,budget,Nat.cast_sub room,Nat.cast_one]
    ring

/-- Probability of any rejection matching an unread prekey in the
independent-challenge-key experiment, including adaptive replays. -/
theorem unread_bound (N q : ℕ) (b : Finset Bits) (a : Tree C S K) (legal : Good b a N q)
    (outside : Bits → K) :
    let key := fun (t : b → K) x => if h : x ∈ b then t ⟨x,h⟩ else outside x
    mean (fun t => unread (key t) a [] ∅) ≤
      (q : ℝ) * (1 + (N.choose 2 : ℝ) / Fintype.card S) / Fintype.card K := by
  intro key
  have h := bound_unread N b a [] ∅ outside N q legal (by simp) (by simp)
  have eq (t : b → K) : fill b ∅ outside t = key t := by funext x; simp [fill,key]
  simpa only [eq,budget,salts,List.map_nil,initial] using h

omit [Fintype K] [Nonempty K] in
/-- Cover the full score by the residual score and the unread rejection event. -/
theorem score_le (enc : C × S → K → Bits)
    (binding : ∀ a v c w, enc a v = enc c w → a = c ∧ v = w)
    (k : Bits → K) (a : Tree C S K) :
    score enc true k a [] ∅ ≤ score enc false k a [] ∅ + unread k a [] ∅ :=
  (split_score enc binding k a [] ∅).2

end
end Frodo.Security.Figure5Matching
