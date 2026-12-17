import JointPick
import SelPrice
import TrialPrice

/-! At a fixed setup, the two trials are exactly the branches of one
selector. The rest of the CPA reduction and its tester are unchanged. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open private align coinEnum from WireLocal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4400
set_option pp.maxSteps 320
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)]
variable (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c] (fit : ∀ pk, Parallel.Fits (A.play pk) D Q d)
local notation "J" => GHS5.Slot u c
local notation "Work" => Parallel.Work p W n
local notation "Msg" => Field p
local notation "Rand" => Seed p
local notation "Coins" => Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)


theorem local_selected (θ : Setup p u)
    (inj : Function.Injective (digest (cfg base c θ)))
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered (primitives p base θ.2.1) (cfg base c θ))
       (digest (cfg base c θ) i) ε)
    (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    |actual base A c θ true - actual base A c θ false| ≤
      2*(GHS5.failurePrice Q d (picked base A c Q θ) ε (GHS5.tau u c (Salt p)) +
        GHS5.jointPrice ε Q d (GHS5.tau u c (Salt p)) + overhead p u c Q) +
        Transport.price u c Msg (Salt p) (Q+d) L hL (fixedDelta base A c D Q d fit θ) := by
  let a := cfg base c θ
  let pr := primitives p base θ.2.1
  let start : History p u c := Hist.empty
  let t := A.play a.pubs
  let z : Rand := Classical.arbitrary _
  rw [picked_eq]
  refine combine_selected (actual base A c θ) (fun b => simMean pr a b z t (A.initial a.pubs))
    (onBit base A c Q θ) Q d ε _ _ _ _ lo (by unfold GHS5.tau; positivity)
    (onBit_nonneg base A c Q θ) ?_ ?_
  · intro b
    rw [onBit_eq_trialRate base A c Q θ b inj]
    exact (first_hop pr a inj b z t (A.initial a.pubs) (A.unit a.pubs) D Q d (fit a.pubs)
      ε lo hi spr).trans (avgTrial_price p u c Q d ε lo _ (trialRate_nn base A c Q θ b inj))
  · have he : Public.ciphertexts (richEnc p base) (view base c θ) =
        Exchange.bodyAt (c:=c) (digest a) (registered pr a).enc := by
      funext m r j
      exact (congrFun (congrFun (registered_enc pr a inj j.1) (m j)) (r j)).symm
    unfold fixedDelta
    rw [he,align _ (coinEnum p u c)]
    exact Transport.simulator_rates (digest a) (fun i => (a.keys i).2.2)
      (registered pr a).enc TwoMarks.pad (emit a.g (Parallel.compile t) start)
      (A.initial a.pubs) (A.unit a.pubs) (parallel_paired a.g t start)
      (parallel_bound a t D Q d (fit a.pubs)) inj TwoMarks.pad_sum z large L hL size
end
end Frodo.Security.SeedOnly.Wire
