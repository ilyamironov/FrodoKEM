import PublicTest
import SeedCompare
namespace Frodo.Security.SeedOnly.Transport
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.ReplyLayer
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option pp.maxSteps 350

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "J" => Slot u c
local notation "X" => D × M × S
local notation "I" => Z × QuantumChallengeCell.DB (D × M × S) R
local notation "A" => Code u c D M S R C M Z
local notation "H" => (Slot u c → M) × (Slot u c → R) × Bool
local notation "Y" => Z ⊕ Option (D × M × S)
local notation "B" => Branch.Tree I J M Y H Prod.fst

local notation "Coins" => Exchange.Coins (Slot u c) D M S C
attribute [local instance 2000] Classical.typeDecidableEq
set_option warn.classDefReducibility false
variable [Fintype C] [Nonempty S]
variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)


open Figure5MixtureSecurity SHAKEMatrix
def simulated (z : R) (b : Bool) :=
  mean (flat (Exchange.G D M S)) fun g => mean (flat (Exchange.F C S M)) fun f =>
    mean (flat (J → M)) fun v => mean (flat (J → M)) fun m =>
      mean (flat (J → S)) fun s => simulator ⟨g,f,fb⟩ pk s m v b enc z a ψ

private theorem push {T : Type} [Fintype T] (μ : PMF T) {f g : T → ℝ} {t : ℝ}
    (pt : ∀ i, |f i-g i| ≤ t) : |mean μ f - mean μ g| ≤ t :=
  (mean_abs_diff ..).trans ((mean_mono μ (g:=fun _ => t) (fun i _ => pt i)).trans_eq (const_mean ..))

include cap unit in
theorem issuance (inj : Function.Injective pk) (z : R) (b : Bool)
    (large : 4 ≤ Fintype.card R) :
    |simulated pk fb enc a ψ z b - Exchange.physical pk fb enc a ψ b| ≤ seedCost u c M S R q := by
  unfold simulated Exchange.physical
  apply push
  intro g
  apply push
  intro f
  apply push
  intro v
  exact adaptive_seed ⟨g,f,fb⟩ pk enc v b z inj a ψ unit cap large

theorem simulator_rates (inj : Function.Injective pk)
    (pads : ∀ (m : J → M) (f : (J → M) → ℝ),
      (∑ t : J → M, f (fun j => pad (t j) (m j))) = ∑ k, f k)
    (z : R) (large : 4 ≤ Fintype.card R) (L : ℕ) (hL : 1 ≤ L) (size : 2*(q+d) ≤ L^2) :
    |simulated pk fb enc a ψ z true - simulated pk fb enc a ψ z false| ≤
      2*(seedCost u c M S R q + collision u c M S) + price u c M S (q+d) L hL
        (Signed.delta (Exchange.bodyAt pk enc) (readout pk fb enc pad a ψ unit paired cap)) := by
  have switched := issuance pk fb enc a ψ unit cap inj z
  have h := physical_rates pk fb enc pad a ψ unit paired cap inj pads L hL size
  let target := Exchange.physical pk fb enc a ψ
  let src := simulated pk fb enc a ψ z
  have lhs := abs_sub_le (src true) (target true) (src false)
  have rhs := abs_sub_le (target true) (target false) (src false)
  rw [abs_sub_comm (target false)] at rhs
  unfold src target at lhs rhs
  linarith only [switched true large,switched false large,h,lhs,rhs]

end
end Frodo.Security.SeedOnly.Transport
