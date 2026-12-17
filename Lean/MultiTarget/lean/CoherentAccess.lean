import SelTransfer
import Selector.Actual

/-! Query budget for a public selector in the shared expansion game.
The challenge labels remain hidden. A full encryption table can be
fixed before realizing the selector's output events by query circuits.
The worst-user premise concerns independent key and encryption noise. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Figure5Matching Figure5MeasuredMulti
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4800
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- Access to the key part is counted on all tables. The user event can be
any subset. This avoids paying for each output user separately.
The circuit mixture may depend on the displayed keys and encryption table,
but is independent of the key table it is about to query. -/
def CoherentAccess {p : Profile} {u : ℕ} (w : Weight p u) (b : ℕ) : Prop :=
  ∀ (pk : Fin u → Pub p) (D : Seed p → Buffers p) (S : Finset (Fin u)),
    GHSFrodo.Reprogram.Mixed
      (fun T : Seed p → Buffers p => ∑ i ∈ S, selPublic w (Sum.elim T D) pk i)
      ((b:ℝ)^2)

/-- Average over an independent uniform buffer for each user. -/
def freshMean {U V : Type} [Fintype U] [Fintype V] [Nonempty V]
    (m : (U → V) → ℝ) : ℝ :=
  GHS25.Selector.Seed.E (GHS25.Selector.Shift.Law.uniform (U → V)) m

/-- A majorant of every fresh rate, with mean at most B. No constraint on
the selector appears in this definition. -/
def FreshMax (p : Profile) (u : ℕ) (B : ℝ) : Prop :=
  ∃ m : (Fin u → Buffers p) → ℝ, (∀ v, 0 ≤ m v) ∧
    (∀ v i, bufferRate p (v i) ≤ m v) ∧
    freshMean m ≤ B

theorem freshMax_union (p : Profile) (u : ℕ) :
    FreshMax p u ((u:ℝ) * table4 p) :=
  let N := bufferNoise p u
  ⟨N.m, N.mpos, fun v i => (N.rates v i).2, N.maximum⟩

/-- The key seed repeat cost and key query cost use B. The empirical
encryption-table error uses the single-user bound from Table 4. -/
def coherentCorrection (p : Profile) (u b : ℕ) (B : ℝ) : ℝ :=
  let R := Fintype.card (Seed p)
  B * ((u:ℝ) * ((u:ℝ) - 1) / 2 / R + 4 * (b:ℝ)^2 * u / R) +
    Real.sqrt ((u:ℝ) * table4 p / R)

end
end Frodo.Security.SeedOnly.Wire
