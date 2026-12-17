import PublicCCA

/-! Preserve both signed CPA differences when a second, public setup
(the matrix oracle) still has to be averaged. The CPA branches here use
only public inputs and the two independent left-or-right message vectors. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open private fixed_sel from SelectedEnd
open private Rewind.Signed.mean_sub from SignedCPA
open private Figure5QuantumCPA.atom_bind from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5200
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)

def publicCPABranch (mode : Public.Mode) (b : Bool) : ℝ :=
  Hybrid.win (Public.branch (plainKeys p base u c) (plainEnc p base)
    (resample (Signed.adversary (publicTest base A c D Q d fit) mode)) b)

def publicDifference (mode : Public.Mode) : ℝ :=
  publicCPABranch base A c D Q d fit mode true - publicCPABranch base A c D Q d fit mode false

variable [Fintype (Setup p u)]

theorem publicDifference_eq (mode : Public.Mode) :
    publicDifference base A c D Q d fit mode =
      mean (law p u) (fun θ => fixedDelta base (A θ.2.1) c D Q d (fit θ.2.1) θ mode) := by
  unfold publicDifference publicCPABranch
  rw [← strip_branch,← strip_branch, Signed.branch_eq, Signed.branch_eq]
  simp only [Hybrid.win, Figure5QuantumCPA.atom_bind, fixedDelta, Signed.delta,
    Rewind.Signed.mean_sub]
  rfl

private theorem mean_price {X M S : Type} [Fintype X] [Fintype M] [Fintype S]
    (μ : PMF X) (u c t L : ℕ) (hL : 1 ≤ L) (P : X → Public.Mode → ℝ) :
    mean μ (fun x => Transport.price u c M S t L hL (P x)) ≤
      Transport.price u c M S t L hL (fun m => mean μ (fun x => P x m)) := by
  unfold Transport.price
  apply le_min
  · apply (mean_mono μ (fun _ _ => min_le_left _ _)).trans
    rw [mean_add,mean_scale,const_mean]
  · apply (mean_mono μ (fun _ _ => min_le_right _ _)).trans
    rw [mean_add,mean_scale,const_mean]

/-- Setup-by-setup comparison, before averaging the public matrix.
A possibly negative CPA difference is retained with its correct sign. -/
theorem publicCCA_signedSetup (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicAdv base A c ≤ Bits640.full p base u c Q d L hL
      (publicSelFail base (publicChooser base A c D Q d fit))
      (publicDifference base A c D Q d fit) := by
  unfold publicAdv
  rw [publicSource_eq_mean,publicSource_eq_mean, publicChooser_eq]
  have nn : 0 ≤ overhead p u c Q := by
    unfold overhead seedCost Transport.collision
    dsimp only
    positivity
  have fees := (selected_price (law p u) (fun θ => picked base (A θ.2.1) c Q θ)
    Q d _ (spreadCap p) (GHS5.tau u c (Salt p)) (overhead p u c Q)
    (good base c (spreadCap p)) (fun θ => picked_nonneg base (A θ.2.1) c Q θ)
    (by unfold spreadCap; positivity) (by unfold GHS5.tau; positivity) le_rfl nn).trans
    (add_le_add (badSetup_le p base u c) le_rfl)
  have hx := funext (publicDifference_eq base A c D Q d fit)
  rw [hx]
  apply (mean_abs_diff (law p u) _ _).trans
  apply (mean_mono (law p u) (fun θ _ =>
    fixed_sel base (A θ.2.1) c D Q d (fit θ.2.1) large L hL size θ)).trans
  rw [mean_add]
  exact add_le_add fees (mean_price (law p u) u c (Q+d) L hL
    (fun θ => fixedDelta base (A θ.2.1) c D Q d (fit θ.2.1) θ))

end
end Frodo.Security.SeedOnly.Wire
