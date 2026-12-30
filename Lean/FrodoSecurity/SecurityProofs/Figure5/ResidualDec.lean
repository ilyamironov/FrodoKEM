import SecurityProofs.Figure5.ResidualFlow
import Batteries.Tactic.OpenPrivate

/-! Decapsulation in the comparison with a public list. A rejected query
does not force any unlisted coin in the comparison experiment. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section
variable {u : ℕ} {C S R M : Type}
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]

private theorem upper {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, f x ≤ 1) : mean f ≤ 1 :=
  (mean_le f _ h).trans_eq (mean_const 1)

theorem actual_le_one (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (coins : Bits → R) (a : Flow u C S R) (hid seen : Finset Bits) :
    actual row enc dec coins a hid seen ≤ 1 := by
  induction a generalizing hid seen with
  | stop => exact zero_le_one
  | draw X next ih => simp only [actual]; exact upper fun v => ih v _ _
  | read x next ih =>
    simp only [actual]; split
    · exact le_rfl
    · exact ih _ _ _
  | issue i next ih =>
    simp only [actual]; apply upper; intro m; apply upper; intro s
    split
    · exact le_rfl
    · exact ih _ _ _
  | dec i ct next ih =>
    simp only [actual]
    split
    · exact ih _ _ _
    · split
      · split
        · exact ih _ _ _
        · exact le_rfl
      · exact ih _ _ _

private theorem lower {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  (mean_const 0).symm.trans_le (mean_le _ f h)

theorem actual_nn (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (coins : Bits → R) (a : Flow u C S R) (hid seen : Finset Bits) :
    0 ≤ actual row enc dec coins a hid seen := by
  induction a generalizing hid seen with
  | stop => exact le_rfl
  | draw X next ih => simp only [actual]; exact lower fun v => ih v _ _
  | read x next ih =>
    simp only [actual]; split
    · exact zero_le_one
    · exact ih _ _ _
  | issue i next ih =>
    simp only [actual]; apply lower; intro m; apply lower; intro s
    split
    · exact zero_le_one
    · exact ih _ _ _
  | dec i ct next ih =>
    simp only [actual]; split_ifs <;> first | exact zero_le_one | exact ih _ _ _

variable [Fintype R] [Nonempty R]

theorem trial_nn (row : Row u M S) (enc : Enc u M R C)
    (coins : Bits → R) (dummy : M) (bit : Bool) (a : Flow u C S R) (hid seen : Finset Bits) :
    0 ≤ trial row enc coins dummy bit a hid seen := by
  induction a generalizing hid seen with
  | stop => exact le_rfl
  | draw X next ih => simp only [trial]; exact lower fun v => ih v _ _
  | read x next ih =>
    simp only [trial]; split
    · exact zero_le_one
    · exact ih _ _ _
  | issue i next ih =>
    simp only [trial]; apply lower; intro m; apply lower; intro s
    split
    · exact zero_le_one
    · exact lower fun v => ih _ _ _
  | dec i ct next ih => exact ih _ _ _

omit [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] in
private theorem listed (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (b : Finset Bits) (known : Bits → R) (seen : Finset Bits) (hc : Clean row enc dec known seen)
    (i : Fin u) (ct : C × S) (t : b → R) :
    let m := dec i ct.1
    let x := row i m ct.2
    reply row enc (frozen b known seen t) seen i ct =
      if x ∈ seen ∧ ct.1 = enc i m (known x) then some x else none := by
  intro m x
  have hit (y : M) :
      row i y ct.2 ∈ seen ∧ ct.1 = enc i y (frozen b known seen t (row i y ct.2)) ↔
        y = m ∧ x ∈ seen ∧ ct.1 = enc i m (known x) := by
    constructor
    · rintro ⟨hs,he⟩
      rw [frozen,ite_eq_left hs] at he
      have eq : m = y := (congrArg (dec i) he).trans (hc _ _ _ hs)
      subst y
      exact ⟨rfl,hs,he⟩
    · rintro ⟨rfl,hs,he⟩
      exact ⟨hs,by rw [frozen,ite_eq_left hs]; exact he⟩
  by_cases ok : x ∈ seen ∧ ct.1 = enc i m (known x)
  · rw [ite_eq_left ok,reply_eq_min _ _ _ _ _ _ [m] (fun y => by rw [hit]; simp [ok])]
    rfl
  · rw [ite_eq_right ok,reply_eq_min _ _ _ _ _ _ [] (fun y => by rw [hit]; simp [ok])]
    rfl

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling

theorem dec_le (row : Row u M S) (enc : Enc u M R C) (dec : Fin u → C → M)
    (dummy : M) (b : Finset Bits) (cover : ∀ i m s, row i m s ∈ b) (known : Bits → R)
    (hid seen : Finset Bits) (hc : Clean row enc dec known seen) (hs : Disjoint hid seen)
    (i : Fin u) (ct : C × S) (next : Option Bits → Flow u C S R) (E α : ℝ) (hα : 0 ≤ α)
    (atom : ∀ i m c, mean (fun r => if c = enc i m r then (1:ℝ) else 0) ≤ α)
    (bonus : (b → R) → Option Bits → ℝ)
    (ih : ∀ v, mean (fun t : b → R => actual row enc dec (frozen b known (hid ∪ seen) t) (next v) hid seen) ≤
        mean (fun t : b → R => trial row enc (frozen b known seen t) dummy true (next v) hid seen +
          bonus t v) + E) :
    mean (fun t : b → R => actual row enc dec (frozen b known (hid ∪ seen) t) (.dec i ct next) hid seen) ≤
      mean (fun t : b → R => trial row enc (frozen b known seen t) dummy true (.dec i ct next) hid seen +
        bonus t (reply row enc (frozen b known seen t) seen i ct)) + E + α := by
  let m := dec i ct.1
  let x := row i m ct.2
  simp only [trial, listed row enc dec b known seen hc i ct,actual]
  by_cases hh : x ∈ hid
  · have miss := Finset.disjoint_left.mp hs hh
    simp only [x,m] at hh miss
    simp only [hh, miss, false_and, ↓reduceIte]
    exact (ih none).trans (le_add_of_nonneg_right hα)
  have hh' : row i (dec i ct.1) ct.2 ∉ hid := hh
  simp only [hh', ↓reduceIte]
  by_cases hz : x ∈ seen
  · have val (t : b → R) : frozen b known (hid ∪ seen) t x = known x :=
      ite_eq_left (Finset.mem_union_right _ hz)
    simp only [x,m] at hz val
    simp only [val,hz,true_and,↓reduceIte]
    by_cases he : ct.1 = enc i (dec i ct.1) (known (row i (dec i ct.1) ct.2))
    · simp only [ite_eq_left he]; exact (ih (some x)).trans (le_add_of_nonneg_right hα)
    · simp only [ite_eq_right he]; exact (ih none).trans (le_add_of_nonneg_right hα)
  · let j : b := ⟨x,cover _ _ _⟩
    have val (t : b → R) : frozen b known (hid ∪ seen) t x = t j := by
      simp [frozen,extend,hh,hz,show x ∈ b from cover _ _ _,j]
    simp only [x,m] at hz val
    simp only [val,hz,false_and,↓reduceIte]
    let f (t : b → R) := actual row enc dec (frozen b known (hid ∪ seen) t) (next none) hid seen
    let hit (v : R) := if ct.1 = enc i m v then (1:ℝ) else 0
    have pay : mean (fun t : b → R => hit (t j)) ≤ α := by
      apply (DeferredSampling.resample j (fun _ v => hit v)).trans_le
      simp only [mean_const]
      exact atom i m ct.1
    apply le_trans (b := mean (fun t : b → R => f t + hit (t j)))
    · apply mean_le; intro t
      have pos : 0 ≤ f t := by
        unfold f
        exact actual_nn ..
      unfold hit f m
      split
      · exact le_add_of_nonneg_left pos
      · exact le_add_of_nonneg_right le_rfl
    · rw [mean_add_pointwise]
      exact add_le_add (ih none) pay

end
end Frodo.Security.Figure5Matching
