import PublicSource
import PublicPick
import PublicTGame
import SelectedEnd

/-!
Quantum CCA from CPA and public-key selection with direct expansion access.
The induced CPA procedure recovers T from its public input. Consequently
its signed difference can be averaged before taking the absolute value.
There is one selector for both CPA procedures and all amplification counts.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open private fixed_sel from SelectedEnd
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5200
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)
local notation "J" => GHS5.Slot u c
local notation "Coins" => Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)

/-- Only the common T in the public view determines which circuit to run. -/
def publicTest (v : J → Rich p) : Signed.Test J (Field p) (Salt p) Coins (Body p) :=
  let T := (v (0,0)).2.1
  tester base (A T) c D Q d (fit T) v

def publicChooser : PublicSelection p u :=
  publicInduced (publicPick base A c Q) (publicPick_valid base A c D Q d fit)

variable [Fintype (Setup p u)]

theorem publicChooser_eq :
    publicSelFail base (publicChooser base A c D Q d fit) =
      mean (law p u) (fun θ => picked base (A θ.2.1) c Q θ) :=
  publicGame_eq base c (publicPick base A c Q) (publicPick_valid base A c D Q d fit)

/-- For each mode use its own signed difference. No advice about which
branch wins may depend on the public table, let alone a private key. -/
private theorem public_signed (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicAdv base A c ≤
      mean (law p u) (fun θ => charge base (A θ.2.1) c Q d θ) +
      Transport.price u c (Field p) (Salt p) (Q+d) L hL
        (pkeAdv base c (publicTest base A c D Q d fit)) := by
  unfold publicAdv
  rw [publicSource_eq_mean,publicSource_eq_mean]
  have bound := Signed.reduction (law p u) (view base c) (richEnc p base)
    (publicTest base A c D Q d fit) (fun θ => actual base (A θ.2.1) c θ)
    (fun θ => charge base (A θ.2.1) c Q d θ) (Q+d) L hL
    (fun θ _ => fixed_sel base (A θ.2.1) c D Q d (fit θ.2.1) large L hL size θ)
  rw [strip,strip] at bound
  exact bound

/-- Theorem 2 for arbitrary query bounds and an upper bound on PK-FAIL.
This statement permits unlimited dependence on the expansion table. -/
theorem publicCCA_of_le (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (hδ : publicSelFail base (publicChooser base A c D Q d fit) ≤ δ) :
    publicAdv base A c ≤ Bits640.full p base u c Q d L hL δ
      (pkeAdv base c (publicTest base A c D Q d fit)) := by
  rw [publicChooser_eq] at hδ
  have nn : 0 ≤ overhead p u c Q := by
    unfold overhead seedCost Transport.collision
    dsimp only
    positivity
  have fees := (selected_price (law p u) (fun θ => picked base (A θ.2.1) c Q θ)
    Q d δ (spreadCap p) (GHS5.tau u c (Salt p)) (overhead p u c Q)
    (good base c (spreadCap p)) (fun θ => picked_nonneg base (A θ.2.1) c Q θ)
    (by unfold spreadCap; positivity) (by unfold GHS5.tau; positivity) hδ nn).trans
    (add_le_add (badSetup_le p base u c) le_rfl)
  exact (public_signed base A c D Q d fit large L hL size).trans (add_le_add fees le_rfl)

/-- Direct statement with the user-and-message game in Definition 2. -/
theorem publicCCA (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicAdv base A c ≤ Bits640.full p base u c Q d L hL
      (publicSelFailMessage base (publicChooser base A c D Q d fit).withZero)
      (pkeAdv base c (publicTest base A c D Q d fit)) :=
  publicCCA_of_le base A c D Q d fit large L hL size _ (publicSelFail_withZero base _).ge

/-- Unconditional selection bound, with no cap on the expansion queries. -/
theorem publicCCA_statistical (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicAdv base A c ≤ Bits640.full p base u c Q d L hL (publicWorst p u)
      (pkeAdv base c (publicTest base A c D Q d fit)) :=
  publicCCA_of_le base A c D Q d fit large L hL size _ (publicSelFail_le_worst base _)

end
end Frodo.Security.SeedOnly.Wire
