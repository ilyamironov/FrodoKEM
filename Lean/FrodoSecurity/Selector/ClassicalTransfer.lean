import Selector.ClassicalModel
import Selector.ClassicalPlant
import Selector.ClassicalEmpirical

/-!
# Linear cost of classical access to shared ideal seed expansion

We first replace the empirical encryption score for each fixed label
list, including lists with repetitions. We then average over the key
labels and compare planting on distinct labels to the independent table.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical
open Finset Seed
open Shift.Law (uniform)
open private GHS25.Selector.SeedPrefix.iid_uniform from Selector.SeedPrefix
noncomputable section

variable {Ω U I R V : Type} [Fintype Ω] [Fintype U] [Fintype I] [Fintype R]
    [Fintype V] [Nonempty V] {qXOF L : ℕ} {B δ₁ : ℝ}
    (M : Model Ω U I R V qXOF L B δ₁)

private abbrev Outer (Ω U I V : Type) := (I → V) × (U → V) × Ω
private abbrev Full (Ω U I R V : Type) := Outer Ω U I V × (R → V)
private def baseLaw := joint (uniform (I → V)) (joint (uniform (U → V)) M.μ)
private def fullLaw := joint (baseLaw M) ((uniform V).iid R)
private def keyRate (z : Full Ω U I R V) (i : U) : ℝ := M.p (z.1.2.1 i)
private def failure (k : U → I) (z : Full Ω U I R V) (i : U) (r : R) : ℝ :=
  M.failure (z.1.2.1 (representative k i)) (z.2 r)
private def maxRate (z : Full Ω U I R V) : ℝ := M.m z.1.2.1
private def reported (k : U → I) (z : Full Ω U I R V) : U → ℝ :=
  M.choose z.1.2.2 (z.1.2.1 ∘ representative k) (overwrite k z.1.1 z.1.2.1) z.2
private def refScore (z : Full Ω U I R V) : ℝ :=
  select (M.choose z.1.2.2 z.1.2.1 z.1.1 z.2) (keyRate M z)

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
      select (M.choose w v T D) (fun i => empirical (fun r => M.failure (v i) (D r))))))

private theorem maximum : E (fullLaw M) (maxRate M) ≤ B := by
  simp only [fullLaw, baseLaw, joint_avg, maxRate, E_const]
  exact M.maximum

omit [Fintype R] in
private theorem one_user (j : U) :
    E (baseLaw M) (fun z => M.p (z.2.1 j)) ≤ δ₁ := by
  simp only [baseLaw, joint_avg, E_const]
  rw [← GHS25.Selector.SeedPrefix.iid_uniform U V, iid_row]
  exact M.single

private theorem moments (k : U → I) (i : U) :
    Moments (fullLaw M) (fun z => keyRate M z (representative k i))
      (fun z => failure M k z i) δ₁ := by
  let j := representative k i
  apply ideal_moments (baseLaw M) (uniform V) (fun z => M.p (z.2.1 j))
    (fun z => M.failure (z.2.1 j))
    (fun z => M.binary _) (fun z => M.rate _)
  exact one_user M j

omit [Fintype I] [Fintype R] in
private theorem valid (k : U → I) (z : Full Ω U I R V) :
    IsSelection (reported M k z) := M.valid _ _ _ _

/-- For each label list the expected total of all fresh rates is at
most u δ₁. Equal labels can repeat a summand but do not change its mean. -/
private theorem linear [Nonempty R] (k : U → I) :
    E (fullLaw M) (seeded (failure M) (reported M) k) ≤
      E (fullLaw M) (fresh (keyRate M) (reported M) representative k) +
        (L : ℝ) * Fintype.card U * δ₁ / Fintype.card R := by
  let P := fun (z : Outer Ω U I V) (i : U) => M.p (z.2.1 (representative k i))
  have hsum : E (baseLaw M) (fun z => ∑ i, P z i) ≤ (Fintype.card U : ℝ) * δ₁ := by
    rw [E_sum]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (f := fun i => E (baseLaw M) (fun z => P z i))
        (g := fun _ => δ₁) (fun i _ => one_user M (representative k i)))
  let c := (L : ℝ) / Fintype.card R
  have hc : 0 ≤ c := by unfold c; positivity
  have he : (L : ℝ) * Fintype.card U * δ₁ / Fintype.card R =
      ((Fintype.card U : ℝ) * δ₁) * c := by unfold c; ring
  rw [he]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum hc))
  rw [fullLaw, joint_avg, joint_avg, ← E_mul, ← E_add]
  apply E_mono
  rintro ⟨T,v,w⟩
  let T' := overwrite k T v
  let v' := v ∘ representative k
  let a := M.choose w v' T'
  let h := M.reads w v'
  have pos (i : U) (t : V) : 0 ≤ M.failure (v' i) t := by
    rcases M.binary (v' i) t with h0|h1
    · exact h0.ge
    · exact le_trans zero_le_one h1.ge
  refine (reads_bound a (M.valid w v' T') (h.enc T') (h.encCap T')
    (h.encStable T') (fun i => M.failure (v' i)) pos (P (T,v,w)) (fun _ => M.rate _)).trans_eq ?_
  apply congrArg (_ + ·)
  unfold c
  ring

omit [Fintype R] in
private theorem gain [Nonempty I] (z : Full Ω U I R V) :
    E (distinct M.fit) (fun k => fresh (keyRate M) (reported M) representative k z) ≤
      refScore M z + maxRate M z * ((qXOF : ℝ) * Fintype.card U / Fintype.card I) := by
  rcases z with ⟨⟨T,v,w⟩,D⟩
  let h := M.reads w v
  refine Eq.trans_le ?_ (plant_le M.fit T v (fun t => M.choose w v t D)
    (fun t => M.valid w v t D) (h.keys T D) (h.keyCap T D) (h.keyStable T D)
    (fun i => M.p (v i)) (M.m v) (M.mpos v) (M.rates v))
  apply sum_congr rfl
  intro k _
  by_cases hk : (distinct M.fit).mass k = 0
  · simp [hk]
  have hi := distinct_support M.fit k hk
  have hr : representative k = id := funext fun i => hi (representative_label k i)
  simp only [fresh, reported, hr, Function.comp_id, id_eq, keyRate]

private theorem keys [Nonempty I] :
    E (labels U I) (fun k => E (fullLaw M) (fresh (keyRate M) (reported M) representative k)) ≤
      E (fullLaw M) (refScore M) +
        B * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 / Fintype.card I +
          (qXOF : ℝ) * Fintype.card U / Fintype.card I) := by
  let f := fun k => E (fullLaw M) (fresh (keyRate M) (reported M) representative k)
  let c := (qXOF : ℝ) * Fintype.card U / Fintype.card I
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : 0 ≤ B := (E_nonneg (fullLaw M) (fun z => M.mpos z.1.2.1)).trans (maximum M)
  have lo (k : U → I) : 0 ≤ f k :=
    E_nonneg _ fun z => sum_nonneg fun i _ =>
      mul_nonneg ((valid M k z).nonneg i) (M.rates z.1.2.1 (representative k i)).1
  have hi (k : U → I) : f k ≤ B := by
    apply le_trans _ (maximum M)
    exact E_mono _ fun z =>
      select_le (p := fun i => keyRate M z (representative k i))
        (valid M k z) (M.mpos _) (fun i => (M.rates _ _).2)
  have h : E (distinct M.fit) f ≤ E (fullLaw M) (refScore M) + B * c := by
    unfold f
    rw [E_swap]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (maximum M) hc))
    rw [← E_mul, ← E_add]
    exact E_mono _ (gain M)
  have hr := repeat_bound (α := labels U I) (lab := fun k => k)
    (fun i j hij => (iid_collision i j hij).le)
  refine (cover (distinct_conditional M.fit) lo hi).trans ?_
  refine (add_le_add h (mul_le_mul_of_nonneg_right hr hb)).trans_eq ?_
  unfold c
  ring

/-- An adaptive classical implementation pays a linear key-hiding cost
and the smaller of the empirical second-moment and distinct-read costs. -/
theorem transfer [Nonempty I] [Nonempty R] :
    actualRate M ≤ referenceRate M +
      correction (Fintype.card U) (Fintype.card I) (Fintype.card R) qXOF L B δ₁ := by
  rw [← planted M, ← independent M, correction, ← add_assoc]
  apply le_trans _ (add_le_add (keys M) le_rfl)
  rw [← E_const (labels U I) (min _ _), ← E_add]
  apply E_mono
  intro k
  rw [min_def]
  split
  · exact empirical_bound (p := fun z i => keyRate M z (representative k i))
      (x := failure M k) (moments M k) (valid M k)
  · exact linear M k

end
end GHS25.Selector.ClassicalAccess
