import SecurityProofs.GHSFrodo.Frodo

/-!
# GHS25 on FrodoPKE with a multi-user correctness input

The two error rates below are the exact inputs to the screened reductions.
A bound on either rate is already a bound for the whole key vector. The
corresponding CCA theorem uses it once, without a further factor of u.

The numerical Fourier estimates are external. These theorems require a
proof of the relevant inequality. The two union-bound lemmas recover the
established fallback from the single-key convolution certificate.
-/
namespace Frodo.Security.GHSFrodo
open Frodo.Algebraic PKE QuantumPuncture.Rewind GHS5 HonestBytes
open Frodo.KEM (Profile)
open DeferredSampling (mean)
open private plenty from SecurityProofs.GHSFrodo.Frodo
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
set_option pp.maxSteps 450

section Rates
variable {d : ℕ} {W M : Type} [Fintype W] [Nonempty W] [Fintype M] [Nonempty M]

/-- Expected maximum over users and messages for independent tapes. -/
def freshMultiRate (n u : ℕ) (sample : W → Residue d) (encode : M → Mat d 8 8)
    (decode : Mat d 8 8 → M) : ℝ :=
  Figure5MixtureSecurity.mean (setup sample n u) (worst (scheme n sample encode decode))

/-- Average over the shared table of the conditional expected maximum.
The key-seed type I and encryption-seed type R have separate tags. -/
def seededMultiRate {I R : Type} [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
    (n u : ℕ) (sample : W → Residue d) (encode : M → Mat d 8 8)
    (decode : Mat d 8 8 → M) : ℝ :=
  mean (fun T : Table W I R n => Figure5MixtureSecurity.mean (shortKeys sample T u)
    (worst (shortScheme sample encode decode T)))

end Rates

variable {d n u c : ℕ} [NeZero u] [NeZero c] {W I M R S K Z : Type}
  [Fintype W] [Nonempty W] [Fintype I] [Nonempty I] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  [Fintype Z] [Nonempty Z] [LinearOrder (Design d n × M × S)]

def FreshMultiBound (sample : W → Residue d) (encode : M → Mat d 8 8)
    (decode : Mat d 8 8 → M)
    (A : GHS5.Adversary u c (Design d n) M (Coins W n) (Body d n) S K Z)
    (g h D : ℕ) (δ atom : ℝ) : Prop :=
  let P := scheme n sample encode decode
  let keys := setup sample n u
  ∃ ps : List CPA.Phase, ∀ (z : Coins W n) (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2),
    cca P keys z A false ≤ freshPrice sample encode A.screen.toCPA ps (g+h+D) L pos +
      failurePrice g D δ atom (tau u c S) + jointPrice atom g D (tau u c S) +
      ((u.choose 2 : ℝ) / Fintype.card (Mat d n n)) / 2

def SeededMultiBound (sample : W → Residue d) (encode : M → Mat d 8 8)
    (decode : Mat d 8 8 → M)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) M R (Body d n) S K Z)
    (g h D : ℕ) (δ atom : ℝ) : Prop :=
  let P := fun T : Table W I R n => shortScheme sample encode decode T
  let keys := fun T : Table W I R n => shortKeys sample T u
  let ε : ℝ := 1 / Fintype.card R
  let ps := familySchedule A g h D
  let E := fun T => Compile.online (P T).enc (A T).screen.toCPA ps
  ∀ (z : R) (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2)
    (b : ℕ) (_ : onePass (fun T => (P T).enc) E b) (amp : Bool),
    mean (fun T => cca (P T) (keys T) z (A T) false) ≤
      seedPrice sample encode (fun T => (P T).enc) E (g+h+D) L pos amp b +
      failurePrice g D δ ε (tau u c S) + jointPrice ε g D (tau u c S) +
      ((u.choose 2 : ℝ) / Fintype.card (Mat d n n)) / 2 +
      (u * ((Fintype.card R).choose 2 : ℝ) * atom) / 2

theorem fresh_bound_of_rate (sample : W → Residue d) (encode : M → Mat d 8 8)
    (decode : Mat d 8 8 → M)
    (A : GHS5.Adversary u c (Design d n) M (Coins W n) (Body d n) S K Z)
    (g h D : ℕ) (cap : A.Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card (Coins W n))
    (p : ℝ) (bound : ∀ x, (((PMF.uniformOfFintype W).map sample) x).toReal ≤ p)
    (small : p ≤ 1) (δ : ℝ) (avg : freshMultiRate n u sample encode decode ≤ δ) :
    FreshMultiBound sample encode decode A g h D δ (p^(8*(n+8))) := by
  obtain ⟨ps,result⟩ := fresh_cca_to_lwe sample encode decode A g h D cap fit large
  refine ⟨ps,?_⟩
  intro z L pos size
  have lo : 0 ≤ p := ENNReal.toReal_nonneg.trans (bound 0)
  exact (result z δ _ avg (pow_nonneg lo _) (pow_le_one₀ lo small)
    (spreadOn n u sample encode decode p bound) L pos size).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (setup_collision sample n u) (by norm_num)))

theorem seeded_bound_of_rate (sample : W → Residue d)
    (encode : M → Mat d 8 8) (decode : Mat d 8 8 → M)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) M R (Body d n) S K Z)
    (g h D : ℕ) (cap : ∀ T, (A T).Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card R)
    (p : ℝ) (bound : ∀ x, (((PMF.uniformOfFintype W).map sample) x).toReal ≤ p)
    (δ : ℝ) (avg : seededMultiRate (I:=I) (R:=R) n u sample encode decode ≤ δ) :
    SeededMultiBound sample encode decode A g h D δ (p^(8*(n+8))) :=
  screened_cca_to_lwe sample encode decode A g h D cap fit large p bound δ avg

/-- Single-user certificate with the original union bound. -/
theorem fresh_rate_union (p : Profile) (users : ℕ) :
    freshMultiRate p.n users (wordSample p) (symbolEncode p) (symbolDecode p) ≤
      (users:ℝ) * WorstMessage.tableBound p :=
  (fresh_failure (n:=p.n) (wordSample p) (symbolEncode p) (symbolDecode p) users).trans
    (mul_le_mul_of_nonneg_left (profile_failure p) (Nat.cast_nonneg _))

/-- Single-user certificate averaged over ideal tables, including seed reuse. -/
theorem seeded_rate_union (p : Profile) (users : ℕ) :
    seededMultiRate (I:=I) (R:=R) p.n users (wordSample p) (symbolEncode p) (symbolDecode p) ≤
      (users:ℝ) * WorstMessage.tableBound p :=
  (seeded_failure (I:=I) (R:=R) (n:=p.n) (wordSample p) (symbolEncode p)
    (symbolDecode p) users).trans
    (mul_le_mul_of_nonneg_left (profile_failure p) (Nat.cast_nonneg _))

theorem frodo_fresh_of_rate (p : Profile) [LinearOrder (Design (matrixWidth p) p.n × Symbols p × S)]
    (A : GHS5.Adversary u c (Design (matrixWidth p) p.n) (Symbols p)
      (Coins (Fin 65536) p.n) (Body (matrixWidth p) p.n) S K Z)
    (g h D : ℕ) (cap : A.Bounded g h D)
    (fit : u*c ≤ Fintype.card (Symbols p) * Fintype.card S)
    (δ : ℝ) (avg : freshMultiRate p.n u (wordSample p) (symbolEncode p) (symbolDecode p) ≤ δ) :
    FreshMultiBound (wordSample p) (symbolEncode p) (symbolDecode p) A g h D
      δ (((2:ℝ)^profileBits p)⁻¹) := by
  have small : profileCap p ≤ 1 := by
    unfold profileCap
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [← profileCap_pow]
  exact fresh_bound_of_rate _ _ _ A g h D cap fit (plenty _) _ (wordSample_cap p) small δ avg

theorem frodo_seeded_of_rate (p : Profile) [LinearOrder (Design (matrixWidth p) p.n × Symbols p × S)]
    (A : Table (Fin 65536) I R p.n → GHS5.Adversary u c (Design (matrixWidth p) p.n)
      (Symbols p) R (Body (matrixWidth p) p.n) S K Z)
    (g h D : ℕ) (cap : ∀ T, (A T).Bounded g h D)
    (fit : u*c ≤ Fintype.card (Symbols p) * Fintype.card S) (large : 4 ≤ Fintype.card R)
    (δ : ℝ) (avg : seededMultiRate (I:=I) (R:=R) p.n u
      (wordSample p) (symbolEncode p) (symbolDecode p) ≤ δ) :
    SeededMultiBound (wordSample p) (symbolEncode p) (symbolDecode p) A g h D
      δ (((2:ℝ)^profileBits p)⁻¹) := by
  rw [← profileCap_pow]
  exact seeded_bound_of_rate _ _ _ A g h D cap fit large _ (wordSample_cap p) δ avg

end
end Frodo.Security.GHSFrodo
