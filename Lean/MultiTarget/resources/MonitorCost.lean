import MonitorGame
import MonitorPoly

/-! The public inequality and resource guarantee for the same compiled
code. Component bounds suffice for every amplification draw. -/
namespace Frodo.Security.SeedOnly.Assembly
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Games Rewind
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open SparseDB Wire
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c n : ℕ} [NeZero u] [NeZero c]
  {K W : Type} [Fintype K] [Fintype W] [LinearOrder (Derive p)]
open PrivateCoins Simulation

variable {X : Type} [Fintype X] [Fintype (Setup p u)]
    (μ : Law X) (base : X → Ietf.Primitives) (build : X → PublicData p u c → Script p K)
    (b : Budget) (A : X → Table p → Parallel.Strategy p W n u) (D Q d : ℕ)
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)

theorem compiledCCA (r width : ℕ)
    (ok : ∀ x, Parts (build x) (base x) (A x) D Q d (fit x))
    (small : ∀ x z, (build x z).Small r) (bits : Storage.bits K ≤ width)
    (layout : b.users = u ∧ b.cap = c ∧ b.field = Figure5LimitedEncoding.bits p)
    (large : 4 ≤ Fintype.card (Seed p)) (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (hδ : publicJointFail μ base A c D Q d fit ≤ δ) :
    let B := fun x => emit (build x) (Q+d)
    let cost := budget b (Q+d) r width
    publicJointAdv μ base A c ≤ publicLoss μ p base u c Q d L hL δ
      (shortJoint μ base B cost.hashes) ∧
    ∀ x z (mode : Public.Mode) (j : Fin (Meter.draws mode))
      (seed : Coins p (cost.length (Meter.draws mode))),
      monitorTime cost (B x z) (Meter.draws mode) j seed ≤ cost.time (Meter.draws mode) ∧
      monitorSpace cost (B x z) (Meter.draws mode) ≤ cost.space (Meter.draws mode) := by
  exact publicCCA_cost μ base (fun x => emit (build x) (Q+d)) (budget b (Q+d) r width)
    A D Q d fit (fun x => assembled _ _ _ _ _ _ _ (ok x))
    (fun x z => Script.bounded _ b r width (parts_length _ _ _ _ _ _ _ (ok x) z)
      (small x z) bits)
    ⟨layout.1,layout.2.1,rfl,layout.2.2⟩ large L hL size δ hδ

end
end Frodo.Security.SeedOnly.Assembly
