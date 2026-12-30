import PublicJoint
import ReleaseQuantum

/-! The one-pass joint game uses a common randomness law for the duplicate-key
probability and both advantages. We convert every summand to the units used
by the compact bound, for each of the three standard salted profiles. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Rewind
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {X : Type} [Fintype X] (μ : Law X)

/-- The expanded one-pass loss after averaging. B includes the CPA multiplier. -/
def onePassLoss (p : Profile) (base : X → Ietf.Primitives) (u c Q d : ℕ)
    (δ B : ℝ) : ℝ :=
  let ε := spreadCap p
  (μ.avg (fun x => duplicateKeyMass p (base x) u) +
    (u.choose 2 : ℝ)/Fintype.card (Field p) + 1/(2:ℝ)^exceptionBits p) +
  2 * (GHS5.failurePrice Q d δ ε (GHS5.tau u c (Salt p)) +
    GHS5.jointPrice ε Q d (GHS5.tau u c (Salt p)) + overhead p u c Q) +
  (B + (80/3)*((Q+d:ℕ):ℝ)^2*Public.tau (GHS5.Slot u c) (Salt p) / Fintype.card (Field p))

set_option exponentiation.threshold 512 in
theorem onePassSeedLarge (p : Profile) (std : p.variant = .standard) :
    4 ≤ Fintype.card (Seed p) := by
  cases lev : p.level <;>
    simp [Figure5Profile.Seed, Figure5ExpansionAtom.byte_card, Profile.seedSEBytes,
      Profile.secBytes, Profile.b, lev, std]

private theorem chooseTwoReal (N : ℕ) :
    (N.choose 2 : ℝ) = (N:ℝ)*(N-1)/2 := by
  cases N with
  | zero => simp
  | succ n =>
    have pair : (n+1)*n = (n+1).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq n 1
    have cast : ((n+1 : ℕ):ℝ)*n = ((n+1).choose 2 : ℝ) * 2 := by exact_mod_cast pair
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), ← cast, Nat.cast_add_one, add_sub_cancel_right]

private theorem normalizeOnce (Q d : ℕ) (M N U H δ Dpk β B : ℝ) (hm : 0 < M)
    (hn : 0 ≤ N) (hH : 0 ≤ H) :
    let τ := 1 + H/M^2
    (Dpk + U/M + β) +
      2 * (GHS5.failurePrice Q d δ (1/M^2) τ + GHS5.jointPrice (1/M^2) Q d τ +
        (Real.sqrt (N * (5/M^2 + 4*(Q+N)/(M*M^2))) + H/(M*M^2))) +
      (B + (80/3)*((Q+d:ℕ):ℝ)^2*τ/M) =
    ReleaseQuantum.expanded .once Q d M N U τ δ Dpk β B := by
  intro τ
  have scale : Real.sqrt (N * (5/M^2 + 4*(Q+N)/(M*M^2))) =
      Real.sqrt (N*(5+4*(Q+N)/M))/M := by
    rw [show N * (5/M^2 + 4*(Q+N)/(M*M^2)) = N*(5+4*(Q+N)/M)/M^2 by
      rw [div_mul_eq_div_div, ← add_div, ← mul_div_assoc N],
      Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
  have rt : Real.sqrt (1/M^2) = 1/M := by rw [← one_div_pow, Real.sqrt_sq (by positivity)]
  have nt : 0 ≤ τ := by unfold τ; positivity
  rw [ReleaseQuantum.expanded, ReleaseQuantum.guess, GHS5.failurePrice, GHS5.jointPrice_eq,
    Real.sqrt_mul nt, rt, scale, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show τ - 1 = H/M^2 from add_sub_cancel_left .., div_mul_eq_div_div H]
  ring

/-- From the expanded game bound to the compact one-pass inequality.
The seed and salt each have M² possible values. The exceptional probability
and the non-seed part of a public-key collision are at most M⁻³. -/
theorem onePassProfile (p : Profile) (std : p.variant = .standard)
    (base : X → Ietf.Primitives) (u c Q d : ℕ) [NeZero u] [NeZero c]
    (A δ B : ℝ) (hA : A ≤ 1) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (full : A ≤ onePassLoss μ p base u c Q d δ B) :
    let N := ((u*c:ℕ):ℝ)
    let M := (2:ℝ)^(8*p.secBytes)
    let τ := 1 + N*(N-1)/(2*M^2)
    let t := Q+d
    A ≤ B + 16*(Q:ℝ)^2*δ + (ReleaseQuantum.kappa .once t*τ*(t:ℝ)^2 + (u.choose 2 : ℝ))/M +
      (if N ≤ (t:ℝ)^2 then 0 else 8*τ*Real.sqrt N/M) := by
  intro N M τ t
  let ℓ := 8*p.secBytes
  have bits : 10 ≤ ℓ ∧ ℓ*3 ≤ 9600 := by
    cases lev : p.level <;> norm_num [ℓ, Profile.secBytes, Profile.b, lev]
  have hM : 1024 ≤ M := by
    simpa only [show (2:ℝ)^10 = 1024 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) bits.1
  have hm : 0 < M := by linarith only [hM]
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne u) (NeZero.ne c))
  have saltBits : 8*p.saltBytes = ℓ*2 := by rw [Profile.saltBytes, std]; dsimp [ℓ]; omega
  have seedBits : 8*p.seedSEBytes = ℓ*2 := by rw [Profile.seedSEBytes, std]; dsimp [ℓ]; omega
  have field : (Fintype.card (Field p):ℝ) = M := by
    simp only [Figure5Profile.Field, Figure5ExpansionAtom.byte_card, Nat.cast_pow, Nat.cast_ofNat, M]
  have salts : (Fintype.card (Salt p):ℝ) = M^2 := by
    simp only [Salt, Figure5ExpansionAtom.byte_card, saltBits, pow_mul, Nat.cast_pow, Nat.cast_ofNat, M, ℓ]
  have seeds : (Fintype.card (Seed p):ℝ) = M^2 := by
    simp only [Seed, Figure5ExpansionAtom.byte_card, seedBits, pow_mul, Nat.cast_pow, Nat.cast_ofNat, M, ℓ]
  have sm : seedMass p = 1/M^2 := by rw [seedMass, seedBits, pow_mul]
  have exc : ℓ*3 ≤ exceptionBits p := bits.2.trans (exceptionBits_min p)
  have gamma : ℓ*3 ≤ Spreadness.gamma (SamplerLaw.level p) := by
    rw [← gamma_split p]
    exact exc.trans (Nat.le_add_left _ _)
  have tiny (n : ℕ) (hn : ℓ*3 ≤ n) : 1 / (2 : ℝ)^n ≤ 1/M^3 := by
    unfold M
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have dup := (μ.avg_mono (fun x => duplicateKeyMass_le p (base x) u)).trans_eq (μ.avg_const _)
  rw [sm] at dup
  refine ReleaseQuantum.quantum_compact .once Q d M N (u.choose 2) τ δ _ _ _ A B hM hN
    (Nat.cast_nonneg _) rfl hδ hA hB (tiny _ exc) (tiny _ gamma) dup (full.trans_eq ?_)
  have tauEq : 1 + ((u*c).choose 2 : ℝ)/M^2 = τ := by
    rw [chooseTwoReal, ← div_mul_eq_div_div]
  simp only [onePassLoss, spreadCap, GHS5.tau, Public.tau, overhead, seedCost, Transport.collision,
    GHS5.Slot, Fintype.card_prod, Fintype.card_fin, field, salts, seeds]
  rw [← tauEq]
  exact normalizeOnce Q d M N _ _ δ _ _ B hm (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end
end Frodo.Security.SeedOnly.Wire
