import Selector.Hiding
import Selector.Shift

/-!
# Selection with shared ideal expansion

All distributions in this module are finite. The outer distribution on key
labels is kept separate from the joint randomness of the padded key tapes,
the encryption table and the public simulation. Selection probabilities may
depend arbitrarily on that randomness, including the whole encryption table.
-/

namespace GHS25.Selector.Seed
noncomputable section
open Finset
open scoped Classical

variable {Ω K U R I : Type} [Fintype Ω] [Fintype K] [Fintype U] [Fintype R] [Fintype I]

/-- Use the same finite laws as the one-column tests. -/
abbrev Law (Ω : Type) [Fintype Ω] := Shift.Law Ω

def E (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ w, μ.mass w * f w

theorem E_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : E μ f ≤ E μ g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (μ.nonneg w)

theorem E_nonneg (μ : Law Ω) {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ E μ f :=
  sum_nonneg fun w _ => mul_nonneg (μ.nonneg w) (h w)

theorem E_const (μ : Law Ω) (x : ℝ) : E μ (fun _ => x) = x := by
  simp [E, ← sum_mul, μ.total]

theorem E_add (μ : Law Ω) (f g : Ω → ℝ) :
    E μ (fun w => f w + g w) = E μ f + E μ g := by
  simp [E, mul_add, sum_add_distrib]

theorem E_sub (μ : Law Ω) (f g : Ω → ℝ) :
    E μ (fun w => f w - g w) = E μ f - E μ g := by
  simp [E, mul_sub, sum_sub_distrib]

theorem E_mul (μ : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    E μ (fun w => f w * c) = E μ f * c := by
  simp [E, sum_mul, mul_assoc]

theorem E_sum (μ : Law Ω) (f : Ω → U → ℝ) :
    E μ (fun w => ∑ i, f w i) = ∑ i, E μ (fun w => f w i) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem E_swap (μ : Law Ω) (ν : Law K) (f : Ω → K → ℝ) :
    E μ (fun w => E ν (f w)) = E ν (fun k => E μ (fun w => f w k)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_sq (μ : Law Ω) (f : Ω → ℝ) : E μ f ^ 2 ≤ E μ (fun w => f w ^ 2) := by
  have h := E_nonneg μ (fun w => sq_nonneg (f w - E μ f))
  simp only [sub_sq, show ∀ x y : ℝ, 2 * x * y = x * (2 * y) from fun x y => by ring,
    E_add, E_sub, E_const, E_mul] at h
  linarith

/-- Marginal identities for a Bernoulli table with conditionally independent
entries of mean p. They are required within each user, never across users. -/
structure Moments (μ : Law Ω) (p : Ω → ℝ) (x : Ω → R → ℝ) (δ₁ : ℝ) : Prop where
  binary : ∀ w r, x w r = 0 ∨ x w r = 1
  bound : E μ p ≤ δ₁
  first : ∀ r, E μ (fun w => x w r) = E μ p
  mixed : ∀ r, E μ (fun w => x w r * p w) = E μ (fun w => p w ^ 2)
  pair : ∀ r s, r ≠ s → E μ (fun w => x w r * x w s) = E μ (fun w => p w ^ 2)

omit [Fintype R] in
/-- Only two moments are used. The mixed identity follows by conditioning
on the fixed keys before exposing the encryption table. -/
theorem centered {μ : Law Ω} {p : Ω → ℝ} {x : Ω → R → ℝ} {δ₁ : ℝ}
    (h : Moments μ p x δ₁) (r s : R) :
    E μ (fun w => (x w r - p w) * (x w s - p w)) ≤ if r = s then δ₁ else 0 := by
  have id : ∀ a b t : ℝ, (a-t)*(b-t) = a*b - a*t - b*t + t^2 := by
    intros; ring
  simp only [id, E_add, E_sub, h.mixed]
  by_cases hrs : r = s
  · subst s
    have hxx : (fun w => x w r * x w r) = (fun w => x w r) := by
      funext w
      rcases h.binary w r with he | he <;> simp [he]
    rw [hxx, h.first, ite_eq_left rfl]
    linarith [h.bound, E_nonneg μ (fun w => sq_nonneg (p w))]
  · rw [h.pair r s hrs, ite_eq_right hrs]
    linarith

/-- Empirical failure fraction for one user. -/
def empirical (x : R → ℝ) : ℝ := (∑ r, x r) / Fintype.card R

theorem empirical_variance [Nonempty R] {μ : Law Ω} {p : Ω → ℝ} {x : Ω → R → ℝ}
    {δ₁ : ℝ} (h : Moments μ p x δ₁) :
    E μ (fun w => (empirical (x w) - p w)^2) ≤ δ₁ / Fintype.card R := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hsum : E μ (fun w => (∑ r, (x w r - p w))^2) ≤ (Fintype.card R : ℝ) * δ₁ := by
    simp only [sq, sum_mul, mul_sum, E_sum]
    calc
      _ ≤ ∑ s : R, ∑ r : R, if r = s then δ₁ else (0 : ℝ) :=
        sum_le_sum fun s _ => sum_le_sum fun r _ => centered h r s
      _ = (Fintype.card R : ℝ) * δ₁ := by simp
  have hshift (w : Ω) : (empirical (x w) - p w)^2 =
      (∑ r, (x w r - p w))^2 * (1 / (Fintype.card R : ℝ)^2) := by
    simp only [empirical, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  simp only [hshift, E_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hsum (by positivity))
  field_simp
  exact le_rfl

/-- Selector mass can be below one when the query is missing or invalid. -/
structure IsSelection (a : U → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  total : ∑ i, a i ≤ 1

def select (a p : U → ℝ) : ℝ := ∑ i, a i * p i

theorem select_le {a p : U → ℝ} {m : ℝ} (ha : IsSelection a) (hm : 0 ≤ m)
    (h : ∀ i, p i ≤ m) : select a p ≤ m := by
  calc
    select a p ≤ ∑ i, a i * m :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ha.nonneg i)
    _ = (∑ i, a i) * m := (sum_mul _ _ _).symm
    _ ≤ 1 * m := mul_le_mul_of_nonneg_right ha.total hm
    _ = m := one_mul _

/-- The pointwise Euclidean norm of all empirical errors bounds every
individual error, even for users picked after the table has been seen. -/
def radius (d : U → ℝ) : ℝ := Real.sqrt (∑ i, d i ^ 2)

theorem radius_bound (d : U → ℝ) (i : U) : |d i| ≤ radius d := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

theorem expected_radius [Nonempty R] {μ : Law Ω} {p : Ω → U → ℝ}
    {x : Ω → U → R → ℝ} {δ₁ : ℝ}
    (h : ∀ i, Moments μ (fun w => p w i) (fun w => x w i) δ₁) :
    E μ (fun w => radius (fun i => empirical (x w i) - p w i)) ≤
      Real.sqrt ((Fintype.card U : ℝ) * δ₁ / Fintype.card R) := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans (E_sq μ _)
  have hrad (d : U → ℝ) : radius d ^ 2 = ∑ i, d i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  simp only [hrad, E_sum]
  calc
    _ ≤ ∑ _ : U, δ₁ / (Fintype.card R : ℝ) :=
      sum_le_sum fun i _ => empirical_variance (h i)
    _ = (Fintype.card U : ℝ) * δ₁ / Fintype.card R := by simp [mul_div_assoc]

theorem empirical_bound [Nonempty R] {μ : Law Ω} {p a : Ω → U → ℝ}
    {x : Ω → U → R → ℝ} {δ₁ : ℝ}
    (h : ∀ i, Moments μ (fun w => p w i) (fun w => x w i) δ₁)
    (ha : ∀ w, IsSelection (a w)) :
    E μ (fun w => select (a w) (fun i => empirical (x w i))) ≤
      E μ (fun w => select (a w) (p w)) +
      Real.sqrt ((Fintype.card U : ℝ) * δ₁ / Fintype.card R) := by
  apply le_trans _ (add_le_add le_rfl (expected_radius (p := p) (x := x) h))
  rw [← E_add]
  apply E_mono
  intro w
  let d i := empirical (x w i) - p w i
  have hd := select_le (p := d) (m := radius d) (ha w) (Real.sqrt_nonneg _)
    (fun i => le_trans (le_abs_self _) (radius_bound d i))
  simp only [select, d, mul_sub, sum_sub_distrib] at hd
  exact (sub_le_iff_le_add'.mp hd)

omit [Fintype I] in
/-- Probability mass of repeated key labels. -/
def repeatMass (α : Law K) (lab : K → U → I) : ℝ :=
  E α (fun k => if Function.Injective (lab k) then 0 else 1)

omit [Fintype I] in
private def pairTerm (lab : U → I) (i j : U) : ℝ :=
  if i = j then 0 else if lab i = lab j then 1 else 0

omit [Fintype I] [Fintype U] in
private theorem pair_nonneg (lab : U → I) (i j : U) : 0 ≤ pairTerm lab i j := by
  unfold pairTerm
  split_ifs <;> norm_num

omit [Fintype I] in
private theorem pair_count (lab : U → I) :
    (if Function.Injective lab then (0 : ℝ) else 1) * 2 ≤
      ∑ i, ∑ j, pairTerm lab i j := by
  have row (i : U) : 0 ≤ ∑ j, pairTerm lab i j :=
    sum_nonneg fun j _ => pair_nonneg lab i j
  by_cases hi : Function.Injective lab
  · rw [ite_eq_left hi, zero_mul]
    exact sum_nonneg fun i _ => row i
  rw [ite_eq_right hi, one_mul]
  have h : ∃ i j, lab i = lab j ∧ i ≠ j := by
    by_contra h
    exact hi (fun {i j} he => by
      by_contra hij
      exact h ⟨i, j, he, hij⟩)
  obtain ⟨i, j, hEq, hne⟩ := h
  have r (a b : U) (he : lab a = lab b) (hne : a ≠ b) : 1 ≤ ∑ l, pairTerm lab a l := by
    have hx := single_le_sum (f := pairTerm lab a) (fun l _ => pair_nonneg lab a l)
      (mem_univ b)
    rwa [show pairTerm lab a b = 1 by simp [pairTerm, hne, he]] at hx
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ l, pairTerm lab a l)
    (subset_univ ({i,j} : Finset U)) (fun a _ _ => row a)
  rw [sum_pair hne] at hh
  linarith [r i j hEq hne, r j i hEq.symm hne.symm]

/-- Pairwise-uniform independent labels suffice for the usual birthday
bound. The two ordered copies of every collision account for the factor 2. -/
theorem repeat_bound {α : Law K} {lab : K → U → I}
    (hp : ∀ i j, i ≠ j →
      E α (fun k => if lab k i = lab k j then 1 else 0) ≤ 1 / (Fintype.card I : ℝ)) :
    repeatMass α lab ≤ (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 /
      (Fintype.card I : ℝ) := by
  let c := 1 / (Fintype.card I : ℝ)
  have hh (i j : U) : E α (fun k => pairTerm (lab k) i j) ≤
      c - (if i = j then c else 0) := by
    by_cases hij : i = j
    · simp [pairTerm, hij, E_const]
    · simpa [pairTerm, hij, c] using hp i j hij
  have h2 := E_mono α (fun k => pair_count (lab k))
  rw [E_mul, E_sum] at h2
  simp only [E_sum] at h2
  have h3 := le_trans h2 (sum_le_sum fun i _ => sum_le_sum fun j _ => hh i j)
  have h4 : (∑ i : U, ∑ j : U, (c - if i = j then c else 0)) =
      (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) * c := by
    simp [sum_sub_distrib]
    ring
  rw [h4] at h3
  unfold repeatMass
  unfold c at h3
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 by norm_num)
  apply le_trans h3
  exact le_of_eq (by ring)

omit [Fintype I] in
/-- The conditional law on the distinct key labels. -/
def DistinctLaw (α good : Law K) (lab : K → U → I) : Prop :=
  ∀ k, (1 - repeatMass α lab) * good.mass k =
    if Function.Injective (lab k) then α.mass k else 0

omit [Fintype I] in
theorem cover {α good : Law K} {lab : K → U → I} {f : K → ℝ} {B : ℝ}
    (hlaw : DistinctLaw α good lab) (h0 : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B) :
    E α f ≤ E good f + repeatMass α lab * B := by
  have hr : 0 ≤ repeatMass α lab := by
    apply E_nonneg
    intro k
    split_ifs <;> norm_num
  unfold repeatMass E
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  simp only
  by_cases h : Function.Injective (lab k)
  · have hc := hlaw k
    rw [ite_eq_left h] at hc
    rw [ite_eq_left h, mul_zero, zero_mul, add_zero]
    apply mul_le_mul_of_nonneg_right _ (h0 k)
    rw [← hc]
    exact mul_le_of_le_one_left (good.nonneg k) (by linarith)
  · rw [ite_eq_right h, mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (hB k) (α.nonneg k))
      (le_add_of_nonneg_left (mul_nonneg (good.nonneg k) (h0 k)))

omit [Fintype K] [Fintype Ω] in
/-- A label pattern k identifies equal key tapes via their representative
user indices. Padding the unused indices with fresh tapes keeps m unchanged. -/
def fresh (p : Ω → U → ℝ) (a : K → Ω → U → ℝ) (rep : K → U → U)
    (k : K) (w : Ω) : ℝ := select (a k w) (fun i => p w (rep k i))

omit [Fintype K] [Fintype Ω] in
def seeded (x : K → Ω → U → R → ℝ) (a : K → Ω → U → ℝ)
    (k : K) (w : Ω) : ℝ := select (a k w) (fun i => empirical (x k w i))

/-- Average the signed hiding inequality on distinct labels before charging
the repeated-label event. The score can depend on the complete table. -/
theorem planting_bound {α good : Law K} {lab : K → U → I} {μ : Law Ω}
    {p : Ω → U → ℝ} {a : K → Ω → U → ℝ} {rep : K → U → U}
    {m reference : Ω → ℝ} {B : ℝ} {b : ℕ}
    (hlaw : DistinctLaw α good lab)
    (hpairs : ∀ i j, i ≠ j →
      E α (fun k => if lab k i = lab k j then 1 else 0) ≤ 1 / (Fintype.card I : ℝ))
    (ha : ∀ k w, IsSelection (a k w))
    (hp : ∀ w i, 0 ≤ p w i ∧ p w i ≤ m w)
    (hm : ∀ w, 0 ≤ m w) (hB : E μ m ≤ B)
    (hide : ∀ w, |E good (fun k => fresh p a rep k w) - reference w| ≤
      4 * m w * (b : ℝ)^2 * ((Fintype.card U : ℝ) / Fintype.card I)) :
    E α (fun k => E μ (fresh p a rep k)) ≤ E μ reference +
      B * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 / Fintype.card I +
        4 * (b : ℝ)^2 * Fintype.card U / Fintype.card I) := by
  let u := (Fintype.card U : ℝ)
  let t := (Fintype.card I : ℝ)
  let c := 4 * (b : ℝ)^2 * u / t
  have hc : 0 ≤ c := by unfold c u t; positivity
  have hb : 0 ≤ B := (E_nonneg μ hm).trans hB
  have h0 (k : K) : 0 ≤ E μ (fresh p a rep k) :=
    E_nonneg μ fun w => sum_nonneg fun i _ =>
      mul_nonneg ((ha k w).nonneg i) (hp w (rep k i)).1
  have h1 (k : K) : E μ (fresh p a rep k) ≤ B := by
    apply le_trans _ hB
    exact E_mono μ fun w => select_le (p := fun i => p w (rep k i)) (ha k w) (hm w)
      (fun i => (hp w (rep k i)).2)
  have h2 : E good (fun k => E μ (fresh p a rep k)) ≤ E μ reference + B * c := by
    rw [E_swap]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB hc))
    rw [← E_mul, ← E_add]
    apply E_mono
    intro w
    apply sub_le_iff_le_add'.mp
    apply le_trans (le_trans (le_abs_self _) (hide w))
    unfold c t u
    exact le_of_eq (by ring)
  apply le_trans (cover hlaw h0 h1)
  apply le_trans (add_le_add h2 (mul_le_mul_of_nonneg_right (repeat_bound hpairs) hb))
  unfold c t u
  exact le_of_eq (by ring)

variable {A : Type} [Fintype A]

/-- Final measurement in the computational basis, retaining only the user
index. Coordinates with output none have zero reward. -/
def measure (out : A → Option U) (v : A → ℝ) (i : U) : ℝ :=
  ∑ j, if out j = some i then v j ^ 2 else 0

def reward (out : A → Option U) (p : U → ℝ) (j : A) : ℝ :=
  match out j with
  | none => 0
  | some i => p i

theorem measure_score (out : A → Option U) (v : A → ℝ) (p : U → ℝ) :
    select (measure out v) p = Hiding.score (reward out p) v := by
  unfold select measure Hiding.score
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  cases hj : out j with
  | none => simp [reward, hj]
  | some i => simp [reward, hj, mul_comm]

theorem measure_law (out : A → Option U) {v : A → ℝ} (hv : Hiding.sq v = 1) :
    IsSelection (measure out v) := by
  constructor
  · intro i
    exact sum_nonneg fun j _ => by split <;> positivity
  · apply le_trans _ hv.le
    unfold measure Hiding.sq
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    cases hj : out j with
    | none => simpa using sq_nonneg (v j)
    | some i => simp

/-- Assumptions identifying a concrete simulation with the joint finite law.

K is the space of hidden key-label lists. Ω contains independent key tapes,
a base table and any other common randomness. U, R and I index the users,
encryption seeds and key seeds. A indexes basis states of the purified
selector. The representative map uses one padded independent key tape per
distinct key label. The model only needs a circuit on distinct labels.
The measurement probabilities on a repeated-label branch may be arbitrary.
-/
structure Model (Ω K U R I A : Type) [Fintype Ω] [Fintype K] [Fintype U]
    [Fintype R] [Fintype I] [Fintype A] (b : ℕ) (B δ₁ : ℝ) where
  α : Law K
  good : Law K
  lab : K → U → I
  μ : Law Ω
  rep : K → U → U
  p : Ω → U → ℝ
  m : Ω → ℝ
  x : K → Ω → U → R → ℝ
  a : K → Ω → U → ℝ
  out : Ω → A → Option U
  v : Ω → A → ℝ
  alt : Ω → K → A → ℝ
  law : DistinctLaw α good lab
  support : ∀ k, good.mass k ≠ 0 → Function.Injective (lab k)
  pairs : ∀ i j, i ≠ j →
    E α (fun k => if lab k i = lab k j then 1 else 0) ≤ 1 / (Fintype.card I : ℝ)
  represents : ∀ k i, lab k (rep k i) = lab k i
  rates : ∀ w i, 0 ≤ p w i ∧ p w i ≤ m w
  mpos : ∀ w, 0 ≤ m w
  maximum : E μ m ≤ B
  moments : ∀ k i, Moments μ (fun w => p w (rep k i)) (fun w => x k w i) δ₁
  selection : ∀ k w, IsSelection (a k w)
  path : ∀ w, Hiding.Path good.mass ((Fintype.card U : ℝ) / Fintype.card I) b (v w) (alt w)
  observed : ∀ k w, Function.Injective (lab k) → a k w = measure (out w) (alt w k)

variable {b : ℕ} {B δ₁ : ℝ}

def referenceRate (M : Model Ω K U R I A b B δ₁) : ℝ :=
  E M.μ (fun w => select (measure (M.out w) (M.v w)) (M.p w))

def actualRate (M : Model Ω K U R I A b B δ₁) : ℝ :=
  E M.α (fun k => E M.μ (seeded M.x M.a k))

/-- Terminal rewards on the distinct-label support have exactly the
distribution of the planted selector in the signed hiding experiment. -/
theorem Model.hiding (M : Model Ω K U R I A b B δ₁) (w : Ω) :
    |E M.good (fun k => fresh M.p M.a M.rep k w) -
      select (measure (M.out w) (M.v w)) (M.p w)| ≤
      4 * M.m w * (b : ℝ)^2 * ((Fintype.card U : ℝ) / Fintype.card I) := by
  have ht : E M.good (fun k => fresh M.p M.a M.rep k w) =
      ∑ k, M.good.mass k * Hiding.score (reward (M.out w) (M.p w)) (M.alt w k) := by
    apply sum_congr rfl
    intro k _
    by_cases hk : M.good.mass k = 0
    · simp [hk]
    have h := M.support k hk
    have hrep : ∀ i, M.rep k i = i := fun i => h (M.represents k i)
    simp only [fresh, hrep, M.observed k w h, measure_score]
  rw [ht, measure_score]
  apply Hiding.weighted_hiding M.good.nonneg M.good.total (by positivity) (M.mpos w) _ (M.path w)
  intro j
  unfold reward
  cases M.out w j with
  | none => exact ⟨le_rfl, M.mpos w⟩
  | some i => exact M.rates w i

/-- Abstract transfer for any implementation of the hiding estimate.
The estimate can come from the real path above or a complex circuit. -/
theorem overall [Nonempty R]
    {α good : Law K} {lab : K → U → I} {μ : Law Ω}
    {p : Ω → U → ℝ} {a : K → Ω → U → ℝ} {rep : K → U → U}
    {m reference : Ω → ℝ} {x : K → Ω → U → R → ℝ} {B δ₁ : ℝ} {b : ℕ}
    (law : DistinctLaw α good lab)
    (pairs : ∀ i j, i ≠ j →
      E α (fun k => if lab k i = lab k j then 1 else 0) ≤ 1 / (Fintype.card I : ℝ))
    (rates : ∀ w i, 0 ≤ p w i ∧ p w i ≤ m w)
    (mpos : ∀ w, 0 ≤ m w) (maximum : E μ m ≤ B)
    (moments : ∀ k i, Moments μ (fun w => p w (rep k i)) (fun w => x k w i) δ₁)
    (selection : ∀ k w, IsSelection (a k w))
    (hide : ∀ w, |E good (fun k => fresh p a rep k w) - reference w| ≤
      4 * m w * (b : ℝ)^2 * ((Fintype.card U : ℝ) / Fintype.card I)) :
    E α (fun k => E μ (seeded x a k)) ≤ E μ reference +
      B * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 / Fintype.card I +
        4 * (b : ℝ)^2 * Fintype.card U / Fintype.card I) +
      Real.sqrt ((Fintype.card U : ℝ) * δ₁ / Fintype.card R) := by
  have freshBound := planting_bound law pairs selection rates mpos maximum hide
  apply le_trans _ (add_le_add freshBound le_rfl)
  rw [← E_const α (Real.sqrt _), ← E_add]
  apply E_mono
  intro k
  exact empirical_bound (p := fun w i => p w (rep k i)) (x := x k)
    (moments k) (selection k)

/-- Transfer a public-query rate for independent key tapes to the shared
ideal table. All table-dependent decisions are included in a k w. -/
theorem transfer [Nonempty R] (M : Model Ω K U R I A b B δ₁) :
    actualRate M ≤ referenceRate M +
      B * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 / Fintype.card I +
        4 * (b : ℝ)^2 * Fintype.card U / Fintype.card I) +
      Real.sqrt ((Fintype.card U : ℝ) * δ₁ / Fintype.card R) := by
  exact overall M.law M.pairs M.rates M.mpos M.maximum M.moments M.selection M.hiding

/-- The selector decision gap is charged on the independent-tape rate only.
It is not multiplied by the coherent hiding or empirical correction. -/
theorem seeded_selector [Nonempty R] (M : Model Ω K U R I A b B δ₁)
    {e δstar : ℝ}
    (href : referenceRate M ≤ (1 + 2 * (Fintype.card U : ℝ) * e) * δstar) :
    actualRate M ≤ (1 + 2 * (Fintype.card U : ℝ) * e) * δstar +
      B * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 / Fintype.card I +
        4 * (b : ℝ)^2 * Fintype.card U / Fintype.card I) +
      Real.sqrt ((Fintype.card U : ℝ) * δ₁ / Fintype.card R) :=
  (transfer M).trans (add_le_add (add_le_add href le_rfl) le_rfl)

section IndependentEntries
variable [DecidableEq R]

/-- Independent coupling of auxiliary tapes and a table. -/
def joint (μ : Law Ω) (ν : Law K) : Law (Ω × K) where
  mass z := μ.mass z.1 * ν.mass z.2
  nonneg z := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ν.total, mul_one, μ.total]

theorem joint_avg (μ : Law Ω) (ν : Law K) (f : Ω × K → ℝ) :
    E (joint μ ν) f = E μ (fun w => E ν (fun k => f (w,k))) := by
  simp only [E, joint, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- A fresh row of an iid table has the original law. -/
theorem iid_row (ν : Law K) (r : R) (f : K → ℝ) :
    E (ν.iid R) (fun T => f (T r)) = E ν f := by
  change (ν.iid R).avg (fun T => f (T r)) = ν.avg f
  rw [← ν.resample r (fun T => f (T r))]
  simp only [Function.update_self, Shift.Law.avg_const]

/-- Any two distinct rows have product law. This permits dependence across
users sharing one row, as long as the rows themselves are independent. -/
theorem iid_pair (ν : Law K) (r s : R) (hrs : r ≠ s) (f : K → K → ℝ) :
    E (ν.iid R) (fun T => f (T r) (T s)) =
      E ν (fun t => E ν (f t)) := by
  change (ν.iid R).avg (fun T => f (T r) (T s)) = _
  rw [← ν.resample r (fun T => f (T r) (T s))]
  simp only [Function.update_self, Function.update_of_ne hrs.symm]
  exact congrArg (E ν) (funext fun t => iid_row ν s (f t))

/-- Discharge all moment hypotheses for actual independent table entries.
The failure test may be an arbitrary deterministic predicate of the key
tape and the encryption row. The adversary can still inspect the table. -/
theorem ideal_moments (μ : Law Ω) (ν : Law K) (p : Ω → ℝ)
    (x : Ω → K → ℝ) {δ₁ : ℝ} (binary : ∀ w k, x w k = 0 ∨ x w k = 1)
    (rate : ∀ w, E ν (x w) = p w) (bound : E μ p ≤ δ₁) :
    Moments (joint μ (ν.iid R)) (fun z => p z.1) (fun z r => x z.1 (z.2 r)) δ₁ := by
  constructor
  · exact fun _ _ => binary _ _
  · simpa only [joint_avg, E_const] using bound
  · intro r
    simp only [joint_avg, E_const, iid_row, rate]
  · intro r
    simp only [joint_avg, E_const, E_mul, iid_row, rate, sq]
  · intro r s hrs
    simp only [joint_avg, E_const]
    apply congrArg (E μ)
    funext w
    rw [iid_pair ν r s hrs (fun a b => x w a * x w b)]
    have hx (a : K) : E ν (fun y => x w a * x w y) = x w a * p w := by
      simp only [mul_comm (x w a), E_mul, rate]
    simp only [hx, E_mul, rate, sq]

variable [DecidableEq U] [DecidableEq I] [Nonempty I]

/-- Key-label collision premise for the uniform independent label law. -/
theorem iid_collision (i j : U) (h : i ≠ j) :
    E ((Shift.Law.uniform I).iid U) (fun k => if k i = k j then 1 else 0) =
      1 / (Fintype.card I : ℝ) := by
  rw [iid_pair _ i j h (fun a b : I => if a = b then 1 else 0)]
  have hc (a : I) : E (Shift.Law.uniform I) (fun b => if a = b then 1 else 0) =
      1 / (Fintype.card I : ℝ) := by
    simp [E, Shift.Law.uniform]
  simp only [hc, E_const]

end IndependentEntries

section LabelLaw

variable [DecidableEq U] [DecidableEq I] [Nonempty I]

/-- All labels are initially drawn uniformly with replacement. -/
def labels (U I : Type) [Fintype U] [Fintype I] [DecidableEq U] [Nonempty I] :
    Law (U → I) := (Shift.Law.uniform I).iid U

private def restricted (k : U → I) : ℝ :=
  if Function.Injective k then (labels U I).mass k else 0

private theorem restricted_nonneg (k : U → I) : 0 ≤ restricted k := by
  unfold restricted
  split
  · exact (labels U I).nonneg k
  · exact le_rfl

private theorem normalizer_pos (fit : U ↪ I) : 0 < ∑ k : U → I, restricted k := by
  apply sum_pos' (fun k _ => restricted_nonneg k)
  refine ⟨fit, mem_univ _, ?_⟩
  unfold restricted
  rw [ite_eq_left fit.injective]
  simp only [labels, Shift.Law.iid, Shift.Law.uniform]
  exact prod_pos fun _ _ => by positivity

/-- Uniform labels conditioned on all users having distinct labels.
The embedding fit witnesses the size condition on the two finite domains. -/
def distinct (fit : U ↪ I) : Law (U → I) where
  mass k := restricted k / ∑ l : U → I, restricted l
  nonneg k := div_nonneg (restricted_nonneg k) (normalizer_pos fit).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ (normalizer_pos fit).ne']

theorem distinct_support (fit : U ↪ I) (k : U → I)
    (h : (distinct fit).mass k ≠ 0) : Function.Injective k := by
  by_contra hn
  simp [distinct, restricted, hn] at h

theorem distinct_conditional (fit : U ↪ I) :
    DistinctLaw (labels U I) (distinct fit) (fun k => k) := by
  have norm : 1 - repeatMass (labels U I) (fun k => k) =
      ∑ k : U → I, restricted k := by
    unfold repeatMass E
    conv_lhs => lhs; rw [← (labels U I).total]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hk : Function.Injective k <;> simp [restricted, hk]
  intro k
  rw [norm]
  apply Eq.trans (mul_div_cancel₀ (restricted k) (normalizer_pos fit).ne')
  by_cases hk : Function.Injective k <;> simp [restricted, hk]

theorem distinct_perm (fit : U ↪ I) (σ : Equiv.Perm I) (k : U → I) :
    (distinct fit).mass (σ ∘ k) = (distinct fit).mass k := by
  have same : Function.Injective (σ ∘ k) ↔ Function.Injective k :=
    ⟨Function.Injective.of_comp, fun h => σ.injective.comp h⟩
  simp only [distinct, restricted, same, labels, Shift.Law.iid, Shift.Law.uniform]

/-- Without replacement the label of every fixed user remains uniform.
This is the marginal property used by Hiding.rare_of_labels. -/
theorem distinct_uniform (fit : U ↪ I) (j : U) (a : I) :
    (∑ k, (distinct fit).mass k * (if k j = a then 1 else 0)) =
      1 / (Fintype.card I : ℝ) := by
  let F (z : I) := ∑ k, (distinct fit).mass k * (if k j = z then 1 else 0)
  have same (z : I) : F z = F a := by
    let σ := Equiv.swap a z
    let e := Equiv.arrowCongr (Equiv.refl U) σ
    unfold F
    rw [← e.sum_comp (fun k => (distinct fit).mass k * (if k j = z then 1 else 0))]
    apply sum_congr rfl
    intro k _
    change (distinct fit).mass (σ ∘ k) * (if σ (k j) = z then 1 else 0) = _
    have iff : σ (k j) = z ↔ k j = a := by
      simpa [σ] using (Equiv.swap a z).apply_eq_iff_eq (x := k j) (y := a)
    simp only [distinct_perm, iff]
  have total : (∑ z, F z) = 1 := by
    unfold F
    rw [sum_comm]
    simp only [← mul_sum, Fintype.sum_ite_eq, mul_one, (distinct fit).total]
  rw [sum_eq_card_nsmul (fun z _ => same z), card_univ, nsmul_eq_mul] at total
  exact (eq_div_iff (by positivity : (Fintype.card I : ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans total)

end LabelLaw

section Planting

/-- Canonical user in each nonempty key-label bucket. -/
def representative (k : U → I) (i : U) : U :=
  Classical.choose (show ∃ j, k j = k i from ⟨i, rfl⟩)

omit [Fintype U] [Fintype I] in
theorem representative_label (k : U → I) (i : U) : k (representative k i) = k i :=
  Classical.choose_spec (show ∃ j, k j = k i from ⟨i, rfl⟩)

omit [Fintype U] [Fintype I] in
theorem representative_same (k : U → I) {i j : U} (h : k i = k j) :
    representative k i = representative k j := by
  unfold representative
  congr 1
  rw [h]

omit [Fintype U] [Fintype I] in
theorem representative_idem (k : U → I) (i : U) :
    representative k (representative k i) = representative k i :=
  representative_same k (representative_label k i)

/-- Write one raw tape per distinct label. Every repeated label reads the
same tape, retaining unused independent rows as padding for the maximum. -/
def overwrite (k : U → I) (T : I → A) (v : U → A) (x : I) : A :=
  if h : ∃ i, k i = x then v (Classical.choose h) else T x

omit [Fintype A] [Fintype I] in
theorem overwrite_at (k : U → I) (T : I → A) (v : U → A) (i : U) :
    overwrite k T v (k i) = v (representative k i) := by
  unfold overwrite
  rw [dite_eq_left (show ∃ j, k j = k i from ⟨i,rfl⟩)]
  rfl

private def exchange (k : U → I) (z : (I → A) × (U → A)) : (I → A) × (U → A) :=
  (overwrite k z.1 z.2, fun i => if representative k i = i then z.1 (k i) else z.2 i)

omit [Fintype A] [Fintype I] in
private theorem exchange_involution (k : U → I) : Function.Involutive (exchange (A := A) k) := by
  rintro ⟨T,v⟩
  apply Prod.ext
  · funext x
    by_cases hx : ∃ i, k i = x
    · obtain ⟨i, rfl⟩ := hx
      simp only [exchange, overwrite_at, representative_idem, ite_true, representative_label]
    · simp [exchange, overwrite, hx]
  · funext i
    by_cases hi : representative k i = i <;> simp [exchange, hi, overwrite_at]

/-- Equality of joint laws for an ideal table and all key tapes read from
it. This includes repeated labels. The test may depend on the entire table. -/
theorem planted_mean [Nonempty A] (k : U → I) (f : (I → A) → (U → A) → ℝ) :
    E (Shift.Law.uniform (I → A)) (fun T =>
      E (Shift.Law.uniform (U → A)) (fun v =>
        f (overwrite k T v) (v ∘ representative k))) =
    E (Shift.Law.uniform (I → A)) (fun T => f T (T ∘ k)) := by
  let e : ((I → A) × (U → A)) ≃ ((I → A) × (U → A)) :=
    ⟨exchange k, exchange k, exchange_involution k, exchange_involution k⟩
  let F (z : (I → A) × (U → A)) := f z.1 (z.1 ∘ k)
  have h : E (joint (Shift.Law.uniform (I → A)) (Shift.Law.uniform (U → A)))
      (fun z => F (e z)) = E (joint (Shift.Law.uniform (I → A)) (Shift.Law.uniform (U → A))) F := by
    simp only [E, joint, Shift.Law.uniform, ← mul_sum, e.sum_comp]
  have ee (T : I → A) (v : U → A) : F (e (T,v)) = f (overwrite k T v) (v ∘ representative k) := by
    change f (overwrite k T v) (overwrite k T v ∘ k) = _
    exact congrArg _ (funext (overwrite_at k T v))
  rw [joint_avg, joint_avg] at h
  simpa only [ee, show ∀ T v, F (T,v) = f T (T ∘ k) by intros; rfl, E_const] using h

end Planting

end
end GHS25.Selector.Seed
