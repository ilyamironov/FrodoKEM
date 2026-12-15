import Selector.ForkPrefix

/-!
# Shared-table selection from a counted complex prefix

Key and encryption labels have disjoint tags, and both select independent
uniform raw cells. Condition on all common tapes except the hidden key
labels. For the branch with distinct labels the bound follows by the
complex prefix theorem. Repeated labels remain in the actual distribution.
-/

namespace GHS25.Selector.SeedPrefix
open scoped Classical
open Finset Multiplex Budget Seed
open Shift.Law (uniform)
open Frodo.Security.GHSFrodo
noncomputable section

/-- The circuit receives the user key data but not the hidden labels.
It can interrogate the whole tagged table. The single-key and expected
maximum error bounds refer to independent raw key rows. -/
structure Model (Ω U I R V H : Type) [Fintype Ω] [Fintype U] [Fintype I]
    [Fintype R] [Fintype V] [Fintype H] [Nonempty V] (qXOF : ℕ) (B δ₁ : ℝ) where
  μ : Law Ω
  fit : U ↪ I
  p : V → ℝ
  failure : V → V → ℝ
  binary : ∀ v t, failure v t = 0 ∨ failure v t = 1
  rate : ∀ v, E (uniform V) (failure v) = p v
  single : E (uniform V) p ≤ δ₁
  m : (U → V) → ℝ
  mpos : ∀ v, 0 ≤ m v
  rates : ∀ v i, 0 ≤ p (v i) ∧ p (v i) ≤ m v
  maximum : E (uniform (U → V)) m ≤ B
  circuit : Ω → (U → V) → Table I R V → Multiplex.Unitary H
  init : Ω → (U → V) → H
  output : Ω → (U → V) → H → Option U
  calls : Ω → (U → V) → ℕ
  schedule : ∀ w v, Prefix I R V (circuit w v) (calls w v)
  capped : ∀ w v, calls w v ≤ qXOF

variable {Ω U I R V H : Type} [Fintype Ω] [Fintype U] [Fintype I]
    [Fintype R] [Fintype V] [Fintype H] [Nonempty V]
    {qXOF : ℕ} {B δ₁ : ℝ} (M : Model Ω U I R V H qXOF B δ₁)

private theorem iid_uniform (U V : Type) [Fintype U] [Fintype V] [Nonempty V] :
    (uniform V).iid U = uniform (U → V) := by
  have hm : ((uniform V).iid U).mass = (uniform (U → V)).mass := by
    funext v
    simp only [Shift.Law.iid, Shift.Law.uniform, prod_const, card_univ, Fintype.card_fun,
      Nat.cast_pow, one_div_pow]
  cases he : (uniform V).iid U
  cases hu : uniform (U → V)
  rw [he, hu] at hm
  simp only at hm
  congr

omit [Fintype I] [Fintype V] [Nonempty V] in
theorem overwrite_put (k : U → I) (T : I → V) (v : U → V) :
    overwrite k T v = Plant.put k T v := by
  funext x
  by_cases hx : ∃ i, k i = x
  · simp only [overwrite, Plant.put, dite_eq_left hx]
  · simp only [overwrite, Plant.put, dite_eq_right hx]

/-- A fixed address can only be affected when one of the users has its
label. Conditioning on injectivity keeps each marginal uniform. -/
theorem hit [Nonempty I] (fit : U ↪ I) (a : I) :
    (∑ k, (distinct fit).mass k * (if a ∈ Set.range k then (1 : ℝ) else 0)) ≤
      (Fintype.card U : ℝ) / Fintype.card I := by
  calc
    _ ≤ ∑ k, (distinct fit).mass k * (∑ i, if k i = a then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ ((distinct fit).nonneg k)
      by_cases h : a ∈ Set.range k
      · rw [ite_eq_left h]
        obtain ⟨i, he⟩ := h
        have hu := single_le_sum (f := fun j => if k j = a then (1 : ℝ) else 0)
          (fun j _ => by split <;> norm_num) (mem_univ i)
        simpa only [he, ite_true] using hu
      · rw [ite_eq_right h]
        exact sum_nonneg fun _ _ => by split <;> norm_num
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [distinct_uniform, sum_const, card_univ, nsmul_eq_mul]
      ring

def choose (w : Ω) (v : U → V) (T : I → V) (D : R → V) : U → ℝ :=
  Budget.outcome (M.circuit w v) (M.init w v) (M.output w v) D T

/-- In the real experiment, the user keys are read from the same key
subtable T that is supplied to the circuit. Encryption uses the shared
subtable D. The reported user has empirical seed-averaged failure. -/
def actualRate [Nonempty I] : ℝ :=
  E (labels U I) fun k =>
    E (uniform (I → V)) fun T =>
      E M.μ fun w =>
        E ((uniform V).iid R) fun D =>
          select (choose M w (T ∘ k) T D) (fun i => empirical (fun r => M.failure (T (k i)) (D r)))

/-- Distribution for the two one-column tests, with an independent
persistent table. The score now uses fresh encryption words. -/
def referenceRate : ℝ :=
  E (uniform (I → V)) fun T =>
    E (uniform (U → V)) fun v =>
      E M.μ fun w =>
        E ((uniform V).iid R) fun D =>
          select (choose M w v T D) (fun i => M.p (v i))

private abbrev Outer (Ω U I V : Type) := (I → V) × (U → V) × Ω
private abbrev Full (Ω U I R V : Type) := Outer Ω U I V × (R → V)
private def baseLaw := joint (uniform (I → V)) (joint (uniform (U → V)) M.μ)
private def fullLaw := joint (baseLaw M) ((uniform V).iid R)
private def keyRate (z : Full Ω U I R V) (i : U) : ℝ := M.p (z.1.2.1 i)
private def failure (k : U → I) (z : Full Ω U I R V) (i : U) (r : R) : ℝ :=
  M.failure (z.1.2.1 (representative k i)) (z.2 r)
private def maxRate (z : Full Ω U I R V) : ℝ := M.m z.1.2.1
private def reported (k : U → I) (z : Full Ω U I R V) : U → ℝ :=
  choose M z.1.2.2 (z.1.2.1 ∘ representative k) (overwrite k z.1.1 z.1.2.1) z.2
private def refScore (z : Full Ω U I R V) : ℝ :=
  select (choose M z.1.2.2 z.1.2.1 z.1.1 z.2) (keyRate M z)

private theorem independent : E (fullLaw M) (refScore M) = referenceRate M := by
  simp only [fullLaw, baseLaw, joint_avg, referenceRate, refScore]
  rfl

private theorem planted [Nonempty I] :
    E (labels U I) (fun k => E (fullLaw M) (seeded (failure M) (reported M) k)) = actualRate M := by
  apply congrArg (E (labels U I))
  funext k
  simp only [fullLaw, baseLaw, joint_avg, seeded, reported]
  exact planted_mean k (fun T v =>
    E M.μ (fun w => E ((uniform V).iid R) (fun D =>
      select (choose M w v T D) (fun i => empirical (fun r => M.failure (v i) (D r))))))

private theorem maximum : E (fullLaw M) (maxRate M) ≤ B := by
  simp only [fullLaw, baseLaw, joint_avg, maxRate, E_const]
  exact M.maximum

private theorem moments (k : U → I) (i : U) :
    Moments (fullLaw M) (fun z => keyRate M z (representative k i))
      (fun z => failure M k z i) δ₁ := by
  let j := representative k i
  apply ideal_moments (baseLaw M) (uniform V) (fun z => M.p (z.2.1 j))
    (fun z => M.failure (z.2.1 j))
    (fun z => M.binary _) (fun z => M.rate _)
  simp only [baseLaw, joint_avg, E_const]
  rw [← iid_uniform U V, iid_row]
  exact M.single

private theorem gain [Nonempty I] (z : Full Ω U I R V) :
    |E (distinct M.fit) (fun k => fresh (keyRate M) (reported M) representative k z) -
        refScore M z| ≤
      4 * maxRate M z * (qXOF : ℝ)^2 * ((Fintype.card U : ℝ) / Fintype.card I) := by
  rcases z with ⟨⟨T,v,w⟩,D⟩
  let z : Full Ω U I R V := ((T,v,w),D)
  let α := distinct M.fit
  have hs : E α (fun k => fresh (keyRate M) (reported M) representative k z) =
      ∑ k, α.mass k * Budget.score (M.circuit w v) (M.init w v) (M.output w v) D
        (fun i => M.p (v i)) (Plant.put k T v) := by
    apply sum_congr rfl
    intro k _
    by_cases hk : α.mass k = 0
    · simp [hk]
    have hi := distinct_support M.fit k hk
    have hr : representative k = id := funext fun i => hi (representative_label k i)
    simp only [fresh, reported, z, hr, Function.comp_id, overwrite_put, id_eq, keyRate]
    rfl
  rw [hs]
  exact Prefix.weighted (M.schedule w v) (M.capped w v) D (M.init w v) (M.output w v)
    (fun i => M.p (v i)) (M.m v) (M.mpos v) (M.rates v) α.mass α.nonneg α.total
    (fun k => k) (hit M.fit) T v

/-- Ideal expansion with a single cap on the number of adversarial
XOF calls. The hidden-label cost is charged on the fresh maximum, with
no separate hypothesis on calls by the selector. -/
theorem transfer [Nonempty I] [Nonempty R] :
    actualRate M ≤ referenceRate M +
      B * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 / Fintype.card I +
        4 * (qXOF : ℝ)^2 * Fintype.card U / Fintype.card I) +
      Real.sqrt ((Fintype.card U : ℝ) * δ₁ / Fintype.card R) := by
  rw [← planted M, ← independent M]
  exact overall (p := keyRate M) (m := maxRate M) (rep := representative)
    (distinct_conditional M.fit) (fun i j hij => (iid_collision i j hij).le)
    (fun z => M.rates z.1.2.1) (fun z => M.mpos z.1.2.1) (maximum M) (moments M)
    (fun k z => outcome_valid _ _ _ _ _) (gain M)

end
end GHS25.Selector.SeedPrefix
