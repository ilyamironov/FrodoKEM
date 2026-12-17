import SecurityProofs.Quantum.Figure5.JointProgressNumbers
import Selector.DuplicateQuantum

/-! Adaptive multi-target measured CCA at the standard Frodo-1344 sizes.
The public-key collision probability is included in the additive term. -/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture QuantumDecapInstrument
open Figure5Expansion Figure5ExpansionAtom
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite
set_option synthInstance.maxSize 3400
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
local notation "U" => (2^32:ℕ)
local notation "C" => (2^64:ℕ)
local notation "Q" => (3*C:ℕ)

/-- 2^32 users with 2^64 challenge slots per user. This is a reduction
to one concrete multi-target CPA test, not an absolute bit-security claim.
The term 2^69 multiplies the square root of the *normalized* CPA gap. -/
theorem source_cca_bound_1344_tight {p : Profile} (lev : p.level = .l1344) (std : p.variant = .standard)
    {W : Type} [Fintype W] [LinearOrder (Derive p)] {n : ℕ}
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n U)
    (ok : ∀ pk, Parallel.Fits (A.play pk) Q Q C) :
    |source base A C true - source base A C false| ≤
      2^69 * Real.sqrt (clockPkeAdv base A Q Q C ok (by decide) (finProdFinEquiv (m:=U) (n:=C)).symm) + 1/2^24 := by
  apply (source_cca_bound_1344 lev std base A ok).trans
  rw [add_assoc]
  apply add_le_add_right
  exact (add_le_add_left (duplicateKeyMass_1344_le lev std base U rfl) _).trans (by norm_num)

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
