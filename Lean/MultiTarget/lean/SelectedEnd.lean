import SelLocal

/-! The original measured CCA game and both multi-target CPA tests
are unchanged. Only the selected user's rate enters the correctness term. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 550000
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


variable [Fintype (Setup p u)]

def charge (θ : Setup p u) :=
  if good base c (spreadCap p) θ then
    2*(GHS5.failurePrice Q d (picked base A c Q θ) (spreadCap p) (GHS5.tau u c (Salt p)) +
      GHS5.jointPrice (spreadCap p) Q d (GHS5.tau u c (Salt p)) + overhead p u c Q)
  else 1

private theorem fixed_sel (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) (θ : Setup p u) :
    |actual base A c θ true - actual base A c θ false| ≤
      charge base A c Q d θ + Transport.price u c Msg (Salt p) (Q+d) L hL
        (fixedDelta base A c D Q d fit θ) := by
  unfold charge
  split
  next ok =>
    have hi : spreadCap p ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast show 1 ≤ Fintype.card (Seed p) by omega) (by positivity)
    exact local_selected base A c D Q d fit θ ok.1 (spreadCap p) (by unfold spreadCap; positivity)
      hi ok.2 large L hL size
  next bad =>
    apply le_add_of_le_of_nonneg _ (local_nonneg base A c D Q d fit θ L hL size)
    have prob (b : Bool) : actual base A c θ b ∈ Set.Icc (0:ℝ) 1 :=
      actualMean_prob _ _ b _ _ (A.unit _)
    exact abs_le.mpr ⟨by linarith only [(prob false).2,(prob true).1],
      by linarith only [(prob false).1,(prob true).2]⟩

private theorem charge_bound (δ : ℝ) (avg : mean (law p u) (picked base A c Q) ≤ δ) :
    mean (law p u) (charge base A c Q d) ≤
      (duplicateKeyMass p base u + (u.choose 2 : ℝ)/Fintype.card (Field p) +
        1/(2:ℝ)^exceptionBits p) +
      2 * (GHS5.failurePrice Q d δ (spreadCap p) (GHS5.tau u c (Salt p)) +
        GHS5.jointPrice (spreadCap p) Q d (GHS5.tau u c (Salt p)) + overhead p u c Q) := by
  have nn : 0 ≤ overhead p u c Q := by
    unfold overhead seedCost Transport.collision
    dsimp only
    positivity
  exact (selected_price (law p u) (picked base A c Q) Q d δ (spreadCap p)
    (GHS5.tau u c (Salt p)) (overhead p u c Q) (good base c (spreadCap p))
    (picked_nonneg base A c Q) (by unfold spreadCap; positivity)
    (by unfold GHS5.tau; positivity) avg nn).trans (add_le_add (badSetup_le p base u c) le_rfl)

/-- End-to-end, with a replaceable numerical upper bound on the mean
publicly selected error. The two induced tests have separate resource costs. -/
theorem selection_end_to_end (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (avg : mean (law p u) (picked base A c Q) ≤ δ) :
    Parallel.ScoreCarry.measuredAdv base A c ≤ Bits640.full p base u c Q d L hL δ
      (pkeAdv base c (tester base A c D Q d fit)) := by
  have main := finish base A c (tester base A c D Q d fit) (charge base A c Q d) (Q+d) L hL
    (fun θ _ => fixed_sel base A c D Q d fit large L hL size θ)
  exact main.trans (add_le_add (charge_bound base A c Q d δ avg) le_rfl)


end
end Frodo.Security.SeedOnly.Wire
