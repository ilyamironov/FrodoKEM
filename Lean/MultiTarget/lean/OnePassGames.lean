import OnePassSigned
import PublicJoint

/-!
# Signed one-pass comparison for the shared-oracle games

The public CPA test is unchanged. The term involving its signed difference
must include even the setups on which we pay a unit CCA loss. We prove
nonnegativity of the entire monitor charge on those setups separately.
-/
namespace Frodo.Security.SeedOnly
open QuantumPuncture Rewind Figure5MixtureSecurity SHAKEMatrix
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500

namespace Transport
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence
open private Wire.combine from WireLocal

def onePassPrice (u c : ℕ) (M S : Type) [Fintype M] [Fintype S] (t : ℕ)
    (Δ : Public.Mode → ℝ) : ℝ :=
  (5/3)*t*Δ .once + (80/3)*(t:ℝ)^2*Public.tau (Slot u c) S / Fintype.card M

variable {D M S R C Z : Type} {u c : ℕ}
    [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
    [Fintype D] [Fintype S] [Nonempty S] [Fintype C] [LinearOrder (D × M × S)]
    (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M) (a : Code u c D M S R C M Z) (ψ : State Z)
    (unit : ‖ψ‖ = 1) (paired : Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)
local notation "J" => Slot u c
attribute [local instance 2000] Classical.typeDecidableEq

/-- Even with an arbitrary ciphertext function and a negative signed
difference, the one-pass charge bounds a nonnegative gap. -/
theorem onePass_nonneg (ct : (J → M) → (J → R) → J → C) :
    0 ≤ onePassPrice u c M S (q+d)
      (Signed.delta ct (readout pk fb enc pad a ψ unit paired cap)) := by
  let P := controller pk fb enc pad a ψ unit paired cap
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (Signed.avgGap_nonneg P (Exchange.side true) (Exchange.side false) ct)).trans
    (Signed.delta_once_sharp P (Exchange.side true) (Exchange.side false) ct
      (fun _ _ => rfl) (fun _ _ => rfl))

/-- Pay the original issuance and collision charges on the two sides of
the comparison. Only the bound for the compiled test changes. -/
theorem simulator_once (inj : Function.Injective pk)
    (pads : ∀ (m : J → M) (f : (J → M) → ℝ),
      (∑ t : J → M, f (fun j => pad (t j) (m j))) = ∑ k, f k)
    (z : R) (large : 4 ≤ Fintype.card R) :
    |simulated pk fb enc a ψ z true - simulated pk fb enc a ψ z false| ≤
      2*(seedCost u c M S R q + collision u c M S) + onePassPrice u c M S (q+d)
        (Signed.delta (Exchange.bodyAt pk enc) (readout pk fb enc pad a ψ unit paired cap)) := by
  let P := controller pk fb enc pad a ψ unit paired cap
  apply Wire.combine (simulated pk fb enc a ψ z) (Exchange.physical pk fb enc a ψ)
    _ _ _ (fun b => issuance pk fb enc a ψ unit cap inj z b large)
  exact (Exchange.compare_compiled pk fb enc a ψ P unit pad pads
    (run_eq pk fb enc pad a ψ unit paired cap inj)).trans (add_le_add le_rfl
      (Signed.delta_once_sharp P (Exchange.side true) (Exchange.side false)
        (Exchange.bodyAt pk enc) (fun _ _ => rfl) (fun _ _ => rfl)))

end Transport

namespace Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Figure5Expansion
open Frodo.KEM (Profile)
open Games
open private align coinEnum from WireLocal
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

section FixedSetup
variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : Ietf.Primitives)
    (A : Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ pk, Parallel.Fits (A.play pk) D Q d)

omit [NeZero u] [LinearOrder (Derive p)] [NeZero c] in
private theorem actual_gap_le_one (θ : Setup p u) :
    |actual base A c θ true - actual base A c θ false| ≤ 1 := by
  have prob (b : Bool) : actual base A c θ b ∈ Set.Icc (0:ℝ) 1 :=
    actualMean_prob _ _ b _ _ (A.unit _)
  exact abs_le.mpr ⟨by linarith only [(prob false).2,(prob true).1],
    by linarith only [(prob false).1,(prob true).2]⟩

/-- The setup screen controls the CCA loss only. The CPA experiment
always runs, with the same public inputs on both sides. -/
private theorem fixed_once (large : 4 ≤ Fintype.card (Seed p)) (θ : Setup p u) :
    |actual base A c θ true - actual base A c θ false| ≤
      charge base A c Q d θ + Transport.onePassPrice u c (Field p) (Salt p) (Q+d)
        (fixedDelta base A c D Q d fit θ) := by
  let a := cfg base c θ
  let pr := primitives p base θ.2.1
  let start : History p u c := Hist.empty
  let t := A.play a.pubs
  let z : Seed p := Classical.arbitrary _
  unfold charge
  split
  next ok =>
    have hi : spreadCap p ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast show 1 ≤ Fintype.card (Seed p) by omega) (by positivity)
    have lo : 0 ≤ spreadCap p := by unfold spreadCap; positivity
    rw [picked_eq]
    refine combine_selected (actual base A c θ) (fun b => simMean pr a b z t (A.initial a.pubs))
      (onBit base A c Q θ) Q d _ _ _ _ _ lo (by unfold GHS5.tau; positivity)
      (onBit_nonneg base A c Q θ) ?_ ?_
    · intro b
      rw [onBit_eq_trialRate base A c Q θ b ok.1]
      exact (first_hop pr a ok.1 b z t (A.initial a.pubs) (A.unit a.pubs) D Q d (fit a.pubs)
        _ lo hi ok.2).trans (avgTrial_price p u c Q d _ lo _ (trialRate_nn base A c Q θ b ok.1))
    · have he : Public.ciphertexts (richEnc p base) (view base c θ) =
          Exchange.bodyAt (c:=c) (digest a) (registered pr a).enc := by
        funext m r j
        exact (congrFun (congrFun (registered_enc pr a ok.1 j.1) (m j)) (r j)).symm
      unfold fixedDelta
      rw [he,align _ (coinEnum p u c)]
      exact Transport.simulator_once (digest a) (fun i => (a.keys i).2.2)
        (registered pr a).enc TwoMarks.pad (emit a.g (Parallel.compile t) start)
        (A.initial a.pubs) (A.unit a.pubs) (parallel_paired a.g t start)
        (parallel_bound a t D Q d (fit a.pubs)) ok.1 TwoMarks.pad_sum z large
  next =>
    apply le_add_of_le_of_nonneg (actual_gap_le_one base A c θ)
    unfold fixedDelta
    rw [align _ (coinEnum p u c)]
    exact Transport.onePass_nonneg (digest a) (fun i => (a.keys i).2.2)
      (registered pr a).enc TwoMarks.pad (emit a.g (Parallel.compile t) start)
      (A.initial a.pubs) (A.unit a.pubs) (parallel_paired a.g t start)
      (parallel_bound a t D Q d (fit a.pubs))
      (Public.ciphertexts (richEnc p base) (view base c θ))

end FixedSetup

open GHS25.Selector.Shift (Law)
variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [Fintype (Setup p u)]

/-- The upper endpoint used when the proposed compact loss is already
at least one follows directly from the two acceptance probabilities. -/
theorem publicJointAdv_le_one {X : Type} [Fintype X] (μ : Law X)
    (base : X → Ietf.Primitives) (A : X → Table p → Parallel.Strategy p W n u) (c : ℕ) :
    publicJointAdv μ base A c ≤ 1 := by
  apply (publicAbsAvg μ _).trans
  apply le_trans _ (μ.avg_const 1).le
  apply μ.avg_mono
  intro x
  rw [publicSource_eq_mean, publicSource_eq_mean]
  apply (mean_abs_diff ..).trans
  apply le_trans _ (const_mean (law p u) 1).le
  exact mean_mono _ (fun θ _ => actual_gap_le_one (base x) (A x θ.2.1) c θ)

variable [NeZero u] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c] (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)

/-- All setup-dependent error terms outside the signed monitor bound. -/
def onePassError (p : Profile) (base : Ietf.Primitives) (u c Q d : ℕ) (δ : ℝ) :=
  let τ := GHS5.tau u c (Salt p)
  let ε := spreadCap p
  (duplicateKeyMass p base u + (u.choose 2 : ℝ)/Fintype.card (Field p) +
    1/(2:ℝ)^exceptionBits p) +
  2 * (GHS5.failurePrice Q d δ ε τ + GHS5.jointPrice ε Q d τ + overhead p u c Q)

/-- First average over key coins, the shared expansion table and the
digest oracle. The public matrix setup still has to be averaged. -/
theorem onePass_signedSetup (large : 4 ≤ Fintype.card (Seed p)) :
    publicAdv base A c ≤
      onePassError p base u c Q d (publicSelFail base (publicChooser base A c D Q d fit)) +
      Transport.onePassPrice u c (Field p) (Salt p) (Q+d)
        (publicDifference base A c D Q d fit) := by
  unfold publicAdv onePassError
  rw [publicSource_eq_mean, publicSource_eq_mean, publicChooser_eq]
  have nn : 0 ≤ overhead p u c Q := by
    unfold overhead seedCost Transport.collision
    dsimp only
    positivity
  have fees := (selected_price (law p u) (fun θ => picked base (A θ.2.1) c Q θ)
    Q d _ (spreadCap p) (GHS5.tau u c (Salt p)) (overhead p u c Q)
    (good base c (spreadCap p)) (fun θ => picked_nonneg base (A θ.2.1) c Q θ)
    (by unfold spreadCap; positivity) (by unfold GHS5.tau; positivity) le_rfl nn).trans
    (add_le_add (badSetup_le p base u c) le_rfl)
  apply (mean_abs_diff (law p u) _ _).trans
  apply (mean_mono (law p u) (fun θ _ =>
    fixed_once base (A θ.2.1) c D Q d (fit θ.2.1) large θ)).trans
  rw [mean_add]
  refine add_le_add fees ?_
  unfold Transport.onePassPrice
  rw [mean_add,mean_scale,const_mean,publicDifference_eq]

end Wire
end
end Frodo.Security.SeedOnly
