import Signed640
import WireFinish
import SecurityProofs.Quantum.RewindWork

/-!
# A common decapsulation limit

At 2^64 decapsulation attempts the guessing terms alone exceed one for
FrodoKEM-640. This concerns the upper bound in the reduction. It gives no
lower bound on an adversary's advantage. The statements below apply to
every number of users and challenge slots, and every selection rate.
-/
namespace Frodo.Security.SeedOnly.Wire.EqualLimits
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Figure5MixtureSecurity Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5200
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- The least amplification parameter satisfying the quadratic constraint
at Q = 3 · 2^64 and d = 2^64 is 12,148,002,000. -/
theorem amplification_minimum :
    2*(3*2^64 + 2^64 : ℕ) ≤ 12148002000^2 ∧
    (12148002000 - 1 : ℕ)^2 < 2*(3*2^64 + 2^64) := by
  decide

/-- Exact maximum over the support of the real reversible readout.
The count includes the monitor and its inverse. -/
theorem max_invocations :
    let count := fun j : Fin 12148002000 =>
      (Public.Work.trace j.val).count .monitor + (Public.Work.trace j.val).count .inverse
    (∀ j, count j ≤ 24296003999) ∧ (∃ j, count j = 24296003999) := by
  intro count
  have eq (j : Fin 12148002000) : count j = 2*j.val + 1 := by
    obtain ⟨a,b,_⟩ := Public.Work.invocations j.val
    unfold count
    rw [a,b]
    omega
  constructor
  · intro j
    rw [eq]
    omega
  · refine ⟨⟨12148001999, by decide⟩, ?_⟩
    rw [eq]
    decide

/-- Both multipliers and guessing terms at the common limits, before
including the other simulation costs. -/
theorem price_at_limits (p : Profile) (u c : ℕ) (P : Public.Mode → ℝ) :
    let τ := Public.tau (GHS5.Slot u c) (Salt p)
    let M : ℝ := Fintype.card (Field p)
    Transport.price u c (Field p) (Salt p) (3*2^64+2^64) 12148002000 (by decide) P =
      min (2^67 * P .once + 32*(2^66)^2*τ/M)
        (4 * P (.amplified 12148002000 (by decide)) +
          64*((4*12148002000^2-1)/3)*2^66*τ/M) := by
  intro τ M
  have t : ((3*2^64+2^64 : ℕ) : ℝ) = 2^66 := by norm_num
  unfold Transport.price
  rw [t, show 2 * (2:ℝ)^66 = 2^67 by norm_num, Nat.cast_ofNat]

/-- The amplification constraint implies the second guessing term is
at least as large as the first. Salt multiplicity can only increase them. -/
private theorem guessing (t L : ℕ) (hL : 1 ≤ L) (size : 2*t ≤ L^2)
    (τ : ℝ) (ht : 1 ≤ τ) :
    32*(t:ℝ)^2 ≤ 32*(t:ℝ)^2*τ ∧
    32*(t:ℝ)^2 ≤ 64*((4*(L:ℝ)^2-1)/3)*t*τ := by
  have hs : 2*(t:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast size
  have lo : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hk : (t:ℝ) ≤ (4*(L:ℝ)^2-1)/3 := by nlinarith
  have base := le_mul_of_one_le_right (by positivity : 0 ≤ 32*(t:ℝ)^2) ht
  refine ⟨base, base.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [ht]))⟩
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num : (32:ℝ) ≤ 64) hk (by positivity) (by norm_num))
    (by positivity)

theorem price_floor (p : Profile) (u c t L : ℕ) (hL : 1 ≤ L) (size : 2*t ≤ L^2)
    (P : Public.Mode → ℝ) (nn : ∀ mode, 0 ≤ P mode) :
    32*(t:ℝ)^2 / Fintype.card (Field p) ≤
      Transport.price u c (Field p) (Salt p) t L hL P := by
  have ht : 1 ≤ Public.tau (GHS5.Slot u c) (Salt p) :=
    le_add_of_nonneg_right (by positivity)
  obtain ⟨a,b⟩ := guessing t L hL size _ ht
  unfold Transport.price
  apply le_min
  · exact (div_le_div_of_nonneg_right a (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (nn _)))
  · exact (div_le_div_of_nonneg_right b (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (nn _)))

private theorem duplicate_nonneg (p : Profile) (base : Ietf.Primitives) (u : ℕ) :
    0 ≤ duplicateKeyMass p base u := by
  unfold duplicateKeyMass mean
  refine Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ?_
  unfold Figure5ProspectiveCollision.bad
  dsimp only
  split <;> norm_num

/-- Lower bound on the entire right hand side, valid for all profiles. -/
theorem full_floor (p : Profile) (base : Ietf.Primitives) (u c Q d L : ℕ) (hL : 1 ≤ L)
    (size : 2*(Q+d) ≤ L^2) (δ : ℝ) (P : Public.Mode → ℝ) (nn : ∀ mode, 0 ≤ P mode) :
    32*((Q+d:ℕ):ℝ)^2 / Fintype.card (Field p) ≤
      Bits640.full p base u c Q d L hL δ P := by
  apply (price_floor p u c (Q+d) L hL size P nn).trans
  unfold Bits640.full
  dsimp only
  apply le_add_of_nonneg_left
  have hk := duplicate_nonneg p base u
  rw [GHS5.jointPrice_eq]
  unfold GHS5.failurePrice GHS5.tau seedCost Transport.collision
  dsimp only
  positivity

variable {V : Type} [Fintype V] [Nonempty V]
    (p : Profile) (level : p.level = .l640) (base : Ietf.Primitives) (u c : ℕ)
    (δ : ℝ) (test : (GHS5.Slot u c → Rich p) →
      Signed.Test (GHS5.Slot u c) (Field p) (Salt p) V (Body p))

include level in
private theorem floor640 (Q L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+2^64) ≤ L^2) :
    32*((Q+2^64:ℕ):ℝ)^2 / 2^128 ≤
      Bits640.full p base u c Q (2^64) L hL δ (pkeAdv base c test) := by
  have hm : Fintype.card (Field p) = 2^128 := by
    simp [Figure5Profile.Field, Figure5ExpansionAtom.byte_card, Profile.secBytes, Profile.b, level]
  have nn (mode) : 0 ≤ pkeAdv base c test mode := by
    unfold pkeAdv Public.advantage
    positivity
  have b := full_floor p base u c Q (2^64) L hL size δ _ nn
  rw [hm, Nat.cast_pow, Nat.cast_ofNat] at b
  exact b

include level in
/-- Decapsulation alone makes both quantum bounds vacuous, even at Q = 0. -/
theorem vacuous640 (Q L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+2^64) ≤ L^2) :
    32 ≤ Bits640.full p base u c Q (2^64) L hL δ (pkeAdv base c test) := by
  refine le_trans ?_ (floor640 p level base u c δ test Q L hL size)
  have t : (2:ℝ)^64 ≤ ((Q+2^64:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    exact le_add_of_nonneg_left (by positivity)
  calc
    (32:ℝ) = 32*(2^64)^2/2^128 := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 2) (by norm_num))
      (by positivity)

include level in
/-- The actual query counts of the comparison table force a loss of at least 512. -/
theorem table640 :
    512 ≤ Bits640.full p base u c (3*2^64) (2^64) 12148002000 (by decide)
      δ (pkeAdv base c test) := by
  refine le_trans ?_ (floor640 p level base u c δ test (3*2^64)
     12148002000 (by decide) amplification_minimum.1)
  norm_num

end
end Frodo.Security.SeedOnly.Wire.EqualLimits
