import Selector.GaussianCCA
import ReleaseClassical
import ClassicalTable

/-! Equation (2) for standard salted FrodoKEM. The weighted failure bound is
an input. The CPA test uses one row cover for the entire joint setup, and
its advantage is taken after averaging over that setup. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage)
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

open private rows from SecurityProofs.Figure5.MatchingCCA
open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic
open private profile_rows from SecurityProofs.Figure5.ResidualProfile
open private covered_union from SecurityProofs.Figure5.WeightIdeal
open private joint_le from Selector.DuplicateJoint

private theorem compact_advantage_bounds (law : PMF (Option Bool)) (ok : law none = 0) :
    0 ≤ advantage law ok ∧ advantage law ok ≤ 1 := by
  have lo : 0 ≤ (law (some true)).toReal := ENNReal.toReal_nonneg
  have hi : (law (some true)).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (law.coe_le_one (some true))).trans_eq ENNReal.toReal_one
  have bias : |(law (some true)).toReal - 1/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [lo, hi]
  unfold advantage
  exact ⟨by positivity, by linarith only [bias]⟩

/-- The salt and noise seed each have twice the message length. Both
exceptional probabilities are at most M⁻³ at every standard level. -/
private theorem compact_profile (p : Profile) (std : p.variant = .standard)
    (u cap q qF qD : ℕ) (C P f D W T : ℝ)
    (hC : C ≤ 1) (hP : 0 ≤ P) (hf : 0 ≤ f)
    (hD : D ≤ (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)))
    (hW : W ≤ (q : ℝ) * f) (hT : T ≤ seedMass p + 1 / (2 : ℝ)^exceptionBits p)
    (full : C ≤ P + overhead u (u*cap) q qF qD (Fintype.card (Field p)) (Fintype.card (Salt p))
      (Fintype.card (Field p)) (Fintype.card (Field p)) + D + W + (qD : ℝ)*T) :
    let M := (2 : ℝ)^(8*p.secBytes)
    let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
    C ≤ P + (q : ℝ)*f + (((q : ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  let ℓ := 8*p.secBytes
  let M := (2 : ℕ)^ℓ
  have bits : 1 ≤ ℓ ∧ ℓ*3 ≤ 9600 := by
    cases lev : p.level <;> norm_num [ℓ, Profile.secBytes, Profile.b, lev]
  have hM : 2 ≤ M := by
    simpa only [M, pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) bits.1
  have castM : (M : ℝ) = (2 : ℝ)^ℓ := by simp only [M, Nat.cast_pow, Nat.cast_ofNat]
  have saltBits : 8*p.saltBytes = ℓ*2 := by rw [Profile.saltBytes, std]; dsimp [ℓ]; omega
  have seedBits : 8*p.seedSEBytes = ℓ*2 := by rw [Profile.seedSEBytes, std]; dsimp [ℓ]; omega
  have salts : Fintype.card (Salt p) = M^2 := by
    simp only [Salt, Figure5ExpansionAtom.byte_card, saltBits, pow_mul, M]
  have seed : seedMass p = 1 / (M : ℝ)^2 := by
    rw [seedMass, seedBits, pow_mul, castM]
  have small : ℓ*3 ≤ exceptionBits p := bits.2.trans (exceptionBits_min p)
  have gamma : ℓ*3 ≤ Spreadness.gamma (SamplerLaw.level p) := by
    rw [← gamma_split p]
    exact small.trans (Nat.le_add_left _ _)
  have tiny (n : ℕ) (hn : ℓ*3 ≤ n) : 1 / (2 : ℝ)^n ≤ 1 / (M : ℝ)^3 := by
    rw [castM, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  rw [seed] at hD hT
  rw [keyspace, salts] at full
  have bound := classical_compact_of_overhead u (u*cap) M q qF qD C P f D W T _ _
    hM hC hP hf (tiny _ gamma) (tiny _ small) hD hW hT full
  simpa only [castM] using bound

variable {W : Type} [Fintype W] [Nonempty W]

/-- Joint classical reduction with independent path budgets for G₂, F and
 decapsulation. Only the G₂ budget multiplies the failure bound `f`. -/
theorem cca_joint_compact (p : Profile) (std : p.variant = .standard) (u cap q qF qD : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hF : ∀ x pp, Within publicF (A x pp) qF)
    (hd : ∀ x pp, Within decapsCost (A x pp) qD)
    (ok : gaussGame p u cap base A none = 0) (f : ℝ) (hf : 0 ≤ f)
    (hW : mean (jointSetup W p) (fun x => weighted (pke p (model p (matrixFamily p (base x.1)) x.2))
      (wire p) u cap (A x) (gaussRows p u cap base A)) ≤ (q : ℝ)*f) :
    let family := fun w => matrixFamily p (base w)
    let B := fun x : W × Setup p =>
      profileTest p u cap (family x.1) (fun s => A (x.1,s)) (gaussRows p u cap base A) x.2
    let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
    ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
      let M := (2 : ℝ)^(8*p.secBytes)
      let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
      advantage (gaussGame p u cap base A) ok ≤
        advantage (sharedCPA (jointSetup W p) E u cap B) legal + (q : ℝ)*f +
          (((q : ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  intro family B E
  have cover : ∀ x : W × Setup p, rows (E x) (wire p) u cap (A x) ⊆ gaussRows p u cap base A :=
    fun x => Finset.Subset.trans (unionRows_cover p u cap (family x.1) (fun t => A (x.1,t)) x.2)
      (covered_union (fun w => unionRows p u cap (family w) (fun t => A (w,t))) x.1)
  obtain ⟨legal, full⟩ := cca_shared_weighted (jointSetup W p) E (wire p)
    (fun x => Figure5Profile.key_total p _) (Vector.replicate p.secBytes 0 : Field p) rfl
    (profile_binding p) (profile_rows p) (fun e => Figure5G2Collision.profile_pair_eq p e)
    (Figure5PriorInputs.profile_binds p) u cap q qF qD A (gaussRows p u cap base A) cover hg hF hd ok
  have dup : mean (jointSetup W p) (fun x => duplicate (E x) (wire p) u) ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) :=
    joint_le p _ _ (fun w => mean_duplicate_tight p (family w) u)
  have spread : mean (jointSetup W p) (fun x => meanSpread (E x) u) ≤
      seedMass p + 1 / (2 : ℝ)^exceptionBits p :=
    joint_le p _ _ (fun w => overallSpread_le p (family w) u)
  refine ⟨legal, ?_⟩
  exact compact_profile p std u cap q qF qD _ _ f _ _ _ (compact_advantage_bounds _ ok).2
    (compact_advantage_bounds _ legal).1 hf dup hW spread (max_le_iff.mp full).2

/-- Apply a certified classical table cell to the same test with all three
query budgets set to 2^64. The weighted premise already includes the query count. -/
theorem cca_joint_compact_cell (p : Profile) (std : p.variant = .standard) (u cap : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) (2^64)) (hF : ∀ x pp, Within publicF (A x pp) (2^64))
    (hd : ∀ x pp, Within decapsCost (A x pp) (2^64))
    (ok : gaussGame p u cap base A none = 0)
    {b x : ℝ} (cell : ClassicalTable.Cell (8*p.secBytes) u cap b x)
    (hW : mean (jointSetup W p) (fun t => weighted (pke p (model p (matrixFamily p (base t.1)) t.2))
      (wire p) u cap (A t) (gaussRows p u cap base A)) ≤ (2 : ℝ)^64 * (2 : ℝ)^(-b)) :
    let family := fun w => matrixFamily p (base w)
    let B := fun t : W × Setup p =>
      profileTest p u cap (family t.1) (fun s => A (t.1,s)) (gaussRows p u cap base A) t.2
    let E := fun t : W × Setup p => pke p (model p (family t.1) t.2)
    ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
      advantage (gaussGame p u cap base A) ok ≤
        advantage (sharedCPA (jointSetup W p) E u cap B) legal + (2 : ℝ)^(-x) := by
  intro family B E
  obtain ⟨legal, h⟩ := cca_joint_compact p std u cap (2^64) (2^64) (2^64) base A hg hF hd ok
    ((2 : ℝ)^(-b)) (by positivity) (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hW)
  have three (a : ℝ) : a + a + a = 3*a := by ring
  simp only [Nat.cast_pow, Nat.cast_ofNat, three] at h
  rw [add_assoc] at h
  exact ⟨legal, cell _ _ _ le_rfl h⟩

end
end Frodo.Security.Figure5Matching
