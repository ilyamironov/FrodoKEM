import SecurityProofs.Quantum.Figure5.MultiUserLWE

/-! Limits of the extended-oracle Figure 5 count bounds.

The blind contribution itself forces the full upper bound above one
when q² ≥ 2^59, 2^91 or 2^123 for Frodo-640, -976 or -1344 respectively.
This is a limitation of the inequality, independent of LWE hardness. -/
namespace Frodo.Security
open Frodo Figure5QuantumCPA Figure5Profile Figure5MeasuredCCA Figure5MeasuredCCA.Loose
open Figure5Expansion QuantumAdaptiveLoose SHAKEMatrix
open Figure5GaussianDivergence (ceiling)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 800000

namespace Figure5QuantumSingleUser

private theorem blind_floor (p : Profile) (q : ℕ)
    (hq : 2^(4*p.secBytes-5) ≤ q^2) {ε : ℝ} (he : 0 ≤ ε) :
    1/16 < (q:ℝ) * min 1 (ε + blindLoss p q) := by
  have heq : 5 ≤ 4 * p.secBytes := by
    unfold Profile.secBytes Profile.b
    cases p.level <;> decide
  have hp : 0 < q := by
    by_contra! n
    rw [Nat.eq_zero_of_le_zero n] at hq
    simp at hq
  have hc : (Fintype.card (Field p):ℝ) = ((2:ℝ)^(4*p.secBytes))^2 := by
    change (Fintype.card (Frodo.Ietf.Bytes p.secBytes):ℝ) = _
    rw [Figure5ExpansionAtom.byte_card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show 8*p.secBytes = 4*p.secBytes*2 by omega]
  have hl : (2:ℝ)^(4*p.secBytes) ≤ 32*(q:ℝ)^2 := by
    rw [show 4*p.secBytes = 5 + (4*p.secBytes-5) by omega, pow_add]
    rw [show (2:ℝ)^5 = 32 by norm_num]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by norm_num : (0:ℝ) ≤ 32)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (q:ℝ))]
  apply lt_min
  · have h1 : (1:ℝ) ≤ q := by exact_mod_cast hp
    rw [mul_one]
    exact lt_of_lt_of_le (by norm_num) h1
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) (by positivity))
  unfold blindLoss
  rw [hc, ← inv_pow, Real.sqrt_sq (by positivity), ← mul_assoc, ← pow_two, mul_add]
  have h : (1:ℝ)/16 ≤ (q:ℝ)^2 * (2 * ((2:ℝ)^(4*p.secBytes))⁻¹) := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hl]
  exact h.trans_lt (lt_add_of_pos_left _ (by positivity))

private theorem transfer_floor {x r a c : ℝ}
    (hx : 0 ≤ x) (ht : x ≤ 1) (hr : 0 ≤ r) (ha : 1 < a) (hc : 0 ≤ c) :
    x ≤ (x * Real.exp r)^(1-1/a) + c := by
  have ha' : 0 < a := lt_trans zero_lt_one ha
  have h0 : 0 ≤ 1-1/a := sub_nonneg.mpr ((div_le_iff₀ ha').mpr
    (by simpa using ha.le))
  have h1 : 1-1/a ≤ 1 := sub_le_self _ (by positivity)
  refine le_add_of_le_of_nonneg ((Real.self_le_rpow_of_le_one hx ht h1).trans ?_) hc
  exact Real.rpow_le_rpow hx (le_mul_of_one_le_right hx (Real.one_le_exp_iff.mpr hr)) h0

private theorem sqrt_floor {v : ℝ} (hv : 1/16 < v) : 1 < 4 * Real.sqrt v := by
  have s := Real.sqrt_lt_sqrt (by norm_num) hv
  rw [show Real.sqrt (1/16:ℝ) = 1/4 by
    rw [show (1/16:ℝ) = (1/4)^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)] at s
  linarith only [s]

/-- The full expression from `one_to_lwe` exceeds one for all
nonnegative LWE estimates in this range. The threshold concerns the
sum of the hash query caps, independently of the expansion caps. -/
theorem quantumLweBound_gt_one (p : Profile) (B : QROM.Budget) (qK qE : ℕ)
    {ε : ℝ} (he : 0 ≤ ε) (delta : table4 p ≤ B.delta)
    (hq : 2^(4*p.secBytes-5) ≤ (B.q+B.qF)^2) :
    1 < quantumLweBound p B qK qE ε := by
  have hd : 0 ≤ B.delta := le_trans (by unfold table4; positivity) delta
  have hc : 0 ≤ (ceiling p : ℝ) := by
    unfold ceiling
    cases p.level <;> norm_num
  unfold quantumLweBound
  dsimp only
  refine lt_add_of_lt_of_nonneg ?_ (by unfold QROM.correctnessLoss; positivity)
  refine lt_add_of_lt_of_nonneg ?_ (by unfold QROM.simulationLoss; positivity)
  refine lt_add_of_lt_of_nonneg ?_ (by unfold plantCost; positivity)
  refine lt_add_of_lt_of_nonneg ?_ (by unfold PreHash.price; positivity)
  refine lt_add_of_nonneg_of_lt (by unfold carryCost occScale; positivity) ?_
  apply sqrt_floor
  apply (blind_floor p (B.q+B.qF) hq he).trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact transfer_floor (le_min zero_le_one (add_nonneg he (by unfold blindLoss; positivity)))
    (min_le_left _ _) (by positivity) (NoiseOWGaussian.order_gt_one p) (decoupleLoss_nonneg ..)

/-- At level 640 even the actual LWE term constructed from the
adversary cannot make the bound informative at 2^30 queries. -/
theorem quantumLweBound_gt_one_640 {p : Profile} (level : p.level = .l640)
    {Z : Type} [Fintype Z] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : ExtStrategy p Z) (B : QROM.Budget) (qK qE t : ℕ)
    (delta : table4 p ≤ B.delta) (hq : 2^30 ≤ B.q + B.qF) :
    1 < quantumLweBound p B qK qE (quantumUniformLwe base A t) := by
  refine quantumLweBound_gt_one p B qK qE (quantumUniformLwe_nonneg base A t) delta ?_
  refine le_trans ?_ (Nat.pow_le_pow_left hq 2)
  simp only [Profile.secBytes, Profile.b, level]
  decide

open private Figure5MeasuredCCA.avg_prob Figure5MeasuredCCA.direct_range
  from SecurityProofs.Quantum.Figure5.MeasuredProbability

attribute [local instance] Figure5QuantumCPA.inputFinite

private theorem ext_probability {p : Profile} {Z : Type} [Fintype Z]
    (base : Ietf.Primitives) (A : ExtStrategy p Z) (bit : Bool) :
    extSourceGame base A bit ∈ Set.Icc (0:ℝ) 1 := by
  unfold extSourceGame
  apply Figure5MeasuredCCA.avg_prob
  intro G
  apply Figure5MeasuredCCA.avg_prob
  intro T
  unfold Loose.Context.frozenSource
  dsimp only
  apply Figure5MeasuredCCA.avg_prob
  intro c
  apply Figure5MeasuredCCA.avg_prob
  intro raw
  let pr := primitives p (Figure5FreshGenSource.family p base G) T
  let t := restrictions p raw
  let u := setup pr c t.1 t.2.2
  let a := specialize G T A
  simpa only [a.unit, one_pow] using Figure5MeasuredCCA.direct_range pr u bit t.2.1 (a.play u.pk) none (a.initial u.pk)

/-- In this range the trivial probability bound dominates the entire
right side of `one_to_lwe`, even without the query-cap premise on A. -/
theorem count_bound_trivial {p : Profile} {Z : Type} [Fintype Z] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : ExtStrategy p Z) (B : QROM.Budget) (qK qE t : ℕ)
    (delta : table4 p ≤ B.delta) (hq : 2^(4*p.secBytes-5) ≤ (B.q+B.qF)^2) :
    |extSourceGame base A true - extSourceGame base A false| ≤ 1 ∧
      1 < quantumLweBound p B qK qE (quantumUniformLwe base A t) := by
  have ht := ext_probability base A true
  have hf := ext_probability base A false
  exact ⟨abs_le.mpr ⟨by linarith only [ht.1,hf.2], by linarith only [ht.2,hf.1]⟩,
    quantumLweBound_gt_one _ _ _ _ (quantumUniformLwe_nonneg base A t) delta hq⟩

end Figure5QuantumSingleUser

namespace Figure5QuantumMultiUser
open Figure5QuantumSingleUser Figure5MixtureSecurity QuantumMultiCoins

/-- Every selected slot incurs all other challenges and decapsulations
in its hash budget. This can put even a small public budget above the
threshold for the extended-oracle CCA reduction. -/
theorem slotBound_gt_one (p : Profile) (qG qF qD u cap qK qE : ℕ)
    {ε : ℝ} (he : 0 ≤ ε)
    (hq : 2^(4*p.secBytes-5) ≤ (qG + qF + 3*(u*cap-1) + 4*qD)^2) :
    1 < quantumLweBound p (slotExtBudget p qG qF qD u cap)
      (qK + (u-1)) (qE + (u*cap-1) + qD) ε := by
  refine quantumLweBound_gt_one _ _ _ _ he le_rfl ?_
  simp only [slotExtBudget]
  exact hq.trans (Nat.pow_le_pow_left (by omega) 2)

private theorem sum_gt_one {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ)
    (h : ∀ i, 1 < f i) : 1 < ∑ i, f i := by
  have hc : (1:ℝ) ≤ ∑ _ : I, (1:ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos (α:=I)
  exact hc.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i))

private theorem mean_gt_one {I : Type} [Fintype I] [Nonempty I] (μ : PMF I) (f : I → ℝ)
    (h : ∀ i, 1 < f i) : 1 < mean μ f := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact (h x).trans_le ((const_mean μ (f x)).symm.le.trans
    (mean_mono _ (fun i _ => hx i (Finset.mem_univ _))))

/-- Once the simulated slot budget reaches the threshold, the entire
sum in `multi_ext_to_lwe_sum` exceeds one. This also covers large
challenge counts with few direct hash queries. -/
theorem multi_sum_gt_one {p : Profile} {u cap : ℕ} [NeZero u] [NeZero cap]
    {Z : Type} [Fintype Z] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (ψ : (Fin u → Pub p) → QuantumPuncture.State Z)
    (unit : ∀ pk, ‖ψ pk‖ = 1) (A : MultiExtController p Z u) (qG qF qD qK qE t : ℕ)
    (hq : 2^(4*p.secBytes-5) ≤ (qG + qF + 3*(u*cap-1) + 4*qD)^2) :
    1 < ∑ j : Fin u, ∑ s : Fin cap,
      mean (flat (OtherCoins p j)) fun os =>
        quantumLweBound p (slotExtBudget p qG qF qD u cap)
          (qK + (u-1)) (qE + (u*cap-1) + qD)
          (quantumUniformLwe base (slotExtStrategy base ψ unit A j s os) t) := by
  apply sum_gt_one
  intro j
  apply sum_gt_one
  intro s
  apply mean_gt_one
  intro os
  exact slotBound_gt_one p qG qF qD u cap qK qE (quantumUniformLwe_nonneg ..) hq

end Figure5QuantumMultiUser
end
end Frodo.Security
