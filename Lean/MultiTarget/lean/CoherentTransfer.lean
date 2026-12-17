import CoherentAccess

/-!
# Public selection with a coherently accessible noise oracle

Keep all key and encryption addresses in the experiment. The public
algorithm on an independent copy of the oracle is also the algorithm used
by the single-column DLWE reduction. Its only change of law is charged
using all output events and a single maximum over independent key rates.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Figure5Matching Figure5MeasuredMulti ExtractableFrodoFailure
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 10000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Coherent
open GHS25.Selector hiding fresh
open GHS25.Selector.Seed
open GHS25.Selector.Shift.Law (uniform)
open private GHS25.Selector.Budget.both_parts from Selector.ForkPrefix
open private GHS25.Selector.SeedPrefix.iid_uniform from Selector.SeedPrefix
open private GHS25.Selector.SeedPrefix.unif_E GHS25.Selector.SeedPrefix.iid_E
  GHS25.Selector.SeedPrefix.split_mean from Selector.Actual
open DeferredSampling (mean mean_comm)
open Finset

variable {U I V : Type} [Fintype U] [Fintype I] [Nonempty I] {b : ℕ}

/-- Apply one event bound to the positive and negative parts of the
change in output mass. The event is chosen after averaging hidden labels. -/
private theorem weighted (fit : U ↪ I) (a : (I → V) → U → ℝ)
    (access : ∀ s : Finset U, GHSFrodo.Reprogram.Mixed
      (fun T => ∑ i ∈ s, a T i) ((b:ℝ)^2))
    (p : U → ℝ) (m : ℝ) (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m)
    (T : I → V) (v : U → V) :
    |E (distinct fit) (fun k => select (a (overwrite k T v)) p) - select (a T) p| ≤
      4 * m * (b:ℝ)^2 * ((Fintype.card U:ℝ) / Fintype.card I) := by
  let α := distinct fit
  let d (i : U) := E α (fun k => a (overwrite k T v) i) - a T i
  have bound (s : Finset U) :
      |∑ i ∈ s, d i| ≤ 4 * (b:ℝ)^2 * ((Fintype.card U:ℝ) / Fintype.card I) := by
    have h := (access s).planted α.mass α.nonneg α.total
      ((Fintype.card U:ℝ) / Fintype.card I) (by positivity)
      (fun k => k) (by
        intro x
        apply le_trans _ (SeedPrefix.hit fit x)
        refine sum_le_sum ?_
        intro k _
        by_cases hx : x ∈ Set.range k <;> simp [hx, α]) T v
    simp only [d, sum_sub_distrib, E, SeedPrefix.overwrite_put]
    rw [sum_comm]
    simp only [← mul_sum]
    exact h
  have eq : E α (fun k => select (a (overwrite k T v)) p) - select (a T) p =
      ∑ i, d i * p i := by
    simp only [select, d, sub_mul, sum_sub_distrib, E_sum, E_mul]
  rw [eq]
  exact (GHS25.Selector.Budget.both_parts d p hm hp bound).trans_eq (by ring)

variable {R Z PK : Type} [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]
    [Fintype Z] [Nonempty Z] {B δ : ℝ}

private abbrev World (I R V Z : Type) (U : Type) :=
  ((I → V) × (U → V) × (U → Z)) × (R → V)

private def law₀ (I V Z : Type) (U : Type) [Fintype U] [Fintype I] [Fintype V] [Nonempty V]
    [Fintype Z] [Nonempty Z] :=
  joint (uniform (I → V)) (joint (uniform (U → V)) (uniform (U → Z)))

private def law₁ (I R V Z : Type) (U : Type) [Fintype U] [Fintype I] [Fintype R] [Fintype V]
    [Nonempty V] [Fintype Z] [Nonempty Z] :=
  joint (law₀ I V Z U) ((uniform V).iid R)

private def actual (k : Z → V → PK) (bad : V → V → ℝ)
    (a : (I ⊕ R → V) → (U → PK) → U → ℝ) :=
  mean fun T : I ⊕ R → V => mean fun l : U → I => mean fun z : U → Z =>
    ∑ i, a T (fun j => k (z j) (T (.inl (l j)))) i *
      mean (fun r : R => bad (T (.inl (l i))) (T (.inr r)))

private def independent (k : Z → V → PK) (p : V → ℝ)
    (a : (I ⊕ R → V) → (U → PK) → U → ℝ) :=
  mean fun z : U → Z => mean fun v : U → V =>
    ∑ i, (mean fun T => a T (fun j => k (z j) (v j)) i) * p (v i)

variable (key : Z → V → PK) (f : (I ⊕ R → V) → (U → PK) → U → ℝ)
    (N : ClassicalAccess.Noise U V B δ)

private def report (k : U → I) (w : World I R V Z U) : U → ℝ :=
  f (Sum.elim (overwrite k w.1.1 w.1.2.1) w.2)
    (fun i => key (w.1.2.2 i) (w.1.2.1 (representative k i)))

private def risk (w : World I R V Z U) (i : U) : ℝ := N.p (w.1.2.1 i)
private def fails (k : U → I) (w : World I R V Z U) (i : U) (r : R) : ℝ :=
  N.failure (w.1.2.1 (representative k i)) (w.2 r)
private def ref (w : World I R V Z U) : ℝ :=
  select (f (Sum.elim w.1.1 w.2) (fun i => key (w.1.2.2 i) (w.1.2.1 i))) (risk N w)

omit [Nonempty R] in
/-- Programming the table also works when several users share a label.
The representative of a label supplies the same buffer to all of them. -/
private theorem real_eq :
    actual key N.failure f = E (labels U I) (fun k =>
      E (law₁ I R V Z U) (seeded (fails N) (report key f) k)) := by
  rw [actual, mean_comm, labels, GHS25.Selector.SeedPrefix.iid_E]
  refine equal_means _ _ ?_
  intro k
  simp only [law₁, law₀, joint_avg, seeded, report]
  refine Eq.trans ?_ (planted_mean k (fun (T : I → V) v =>
    E (uniform (U → Z)) (fun z => E ((uniform V).iid R) (fun D =>
      select (f (Sum.elim T D) (fun i => key (z i) (v i)))
        (fun i => empirical fun r => N.failure (v i) (D r)))))).symm
  rw [GHS25.Selector.SeedPrefix.split_mean]
  simp only [GHS25.Selector.SeedPrefix.unif_E, GHS25.Selector.SeedPrefix.iid_E]
  refine equal_means _ _ ?_
  intro T
  rw [mean_comm]
  rfl

omit [Nonempty I] [Nonempty R] in
/-- Average the same procedure with an independent public table. -/
private theorem ref_eq :
    E (law₁ I R V Z U) (ref key f N) = independent key N.p f := by
  simp only [law₁, law₀, joint_avg, ref, GHS25.Selector.SeedPrefix.unif_E, GHS25.Selector.SeedPrefix.iid_E]
  rw [mean_comm, independent, mean_comm (X:=U → Z)]
  refine equal_means _ _ ?_
  intro v
  rw [mean_comm]
  refine equal_means _ _ ?_
  intro z
  let F (T : I ⊕ R → V) := f T (fun i => key (z i) (v i))
  let r (i : U) := N.p (v i)
  refine (GHS25.Selector.SeedPrefix.split_mean (fun T => select (F T) r)).symm.trans ?_
  change mean (fun T => ∑ i, F T i * r i) = ∑ i, (mean fun T => F T i) * r i
  unfold mean
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun i _ => by rw [← sum_mul, div_mul_eq_mul_div]

private theorem transfer (fit : U ↪ I)
    (valid : ∀ T pk, IsSelection (f T pk))
    (access : ∀ (pk : U → PK) (D : R → V) (S : Finset U),
      GHSFrodo.Reprogram.Mixed (fun T : I → V => ∑ i ∈ S, f (Sum.elim T D) pk i) ((b:ℝ)^2)) :
    actual key N.failure f ≤ independent key N.p f +
      (B * ((Fintype.card U:ℝ) * ((Fintype.card U:ℝ)-1) / 2 / Fintype.card I + 4 * (b:ℝ)^2 * Fintype.card U / Fintype.card I) +
        Real.sqrt ((Fintype.card U:ℝ) * δ / Fintype.card R)) := by
  rw [real_eq key f N, ← ref_eq key f N, ← add_assoc]
  let m (w : World I R V Z U) := N.m w.1.2.1
  have mx : E (law₁ I R V Z U) m ≤ B := by
    simp only [m, law₁, law₀, joint_avg, E_const]
    exact N.maximum
  have mo (k : U → I) (i : U) : Moments (law₁ I R V Z U)
      (fun w => risk N w (representative k i)) (fun w => fails N k w i) δ := by
    let j := representative k i
    apply ideal_moments (law₀ I V Z U) (uniform V) (fun z => N.p (z.2.1 j))
      (fun z => N.failure (z.2.1 j)) (fun z => N.binary _) (fun z => N.rate _)
    simp only [law₀, joint_avg, E_const]
    rw [← GHS25.Selector.SeedPrefix.iid_uniform U V, iid_row]
    exact N.single
  have gain (w : World I R V Z U) :
      |E (distinct fit) (fun k => fresh (risk N) (report key f) representative k w) -
        ref key f N w| ≤ 4 * m w * (b:ℝ)^2 * ((Fintype.card U:ℝ) / Fintype.card I) := by
    rcases w with ⟨⟨T,v,z⟩,D⟩
    let pk (i : U) := key (z i) (v i)
    let a (t : I → V) := f (Sum.elim t D) pk
    have eq : E (distinct fit) (fun k =>
        fresh (risk N) (report key f) representative k ((T,v,z),D)) =
        E (distinct fit) (fun k => select (a (overwrite k T v)) (fun i => N.p (v i))) := by
      apply sum_congr rfl
      intro k _
      by_cases hk : (distinct fit).mass k = 0
      · simp [hk]
      have hi := distinct_support fit k hk
      have hr : representative k = id := funext fun i => hi (representative_label k i)
      simp only [fresh, report, risk, hr, id_eq, a, pk]
    rw [eq]
    exact weighted fit a (access pk D) _ (N.m v) (N.mpos v) (N.rates v) T v
  exact (overall (p := risk N) (m := m) (rep := representative)
      (a := report key f) (x := fails N) (reference := ref key f N)
      (distinct_conditional fit) (fun i j hij => (iid_collision i j hij).le)
      (fun w => N.rates w.1.2.1) (fun w => N.mpos w.1.2.1) mx mo
      (fun k w => valid _ _) gain)

end Coherent

open GHS25.Selector.Seed (IsSelection)
open private selPublic_valid from SelTransferMix

/-- The measured Figure 5 average with coherent public key-table reads.
Only the independent-noise score is subsequently multiplied by the
normal-form DLWE factor. -/
theorem coherent_score_bridge {p : Profile} {u b : ℕ} {B : ℝ} [Fintype (Setup p u)]
    (base : Ietf.Primitives) (c : ℕ) (fit : Fin u ↪ Seed p) (w : Weight p u)
    (val : ∀ T pk g fb, IsSelection (w T pk g fb))
    (budget : CoherentAccess w b) (noise : FreshMax p u B) :
    Figure5MixtureSecurity.mean (law p u) (fun θ => ∑ i,
      w θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
        rate p θ.2.1 (θ.1 i).1) ≤
    freshScore (displayed p base) (bufferRate p) (selPublic w) +
      coherentCorrection p u b B := by
  obtain ⟨m, hm, rates, mx⟩ := noise
  let N : GHS25.Selector.ClassicalAccess.Noise (Fin u) (Buffers p) B (table4 p) :=
    { p := bufferRate p, failure := bufferBad p
      binary := (bufferNoise p u).binary, rate := (bufferNoise p u).rate
      single := (bufferNoise p u).single, m := m, mpos := hm
      rates := fun v i => ⟨bufferRate_nonneg p _, rates v i⟩
      maximum := mx }
  rw [sel_score_eq base c w]
  have h := Coherent.transfer (b:=b) (displayed p base) (selPublic w) N fit
    (selPublic_valid w val) budget
  simp only [Fintype.card_fin] at h
  refine Eq.trans_le ?_ (h.trans_eq ?_)
  · refine equal_means _ _ ?_
    intro T
    refine equal_means _ _ ?_
    intro k
    exact equal_means _ _ (fun z => rfl)
  · refine congrArg (· + coherentCorrection p u b B) ?_
    refine equal_means _ _ ?_
    intro z
    exact equal_means _ _ (fun v => rfl)

end
end Frodo.Security.SeedOnly.Wire
