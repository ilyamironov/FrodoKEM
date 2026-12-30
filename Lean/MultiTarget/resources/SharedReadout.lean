import SharedQuantum
import QuantumTest

/-!
# Substituting one shared-oracle monitor

The only correctness obligation concerns the one-pass experiment.
The same executable circuit is used for every amplification draw.
-/
namespace Frodo.Security.Shared
open Frodo Figure5Expansion QuantumPuncture Rewind RewindAmplify SHAKEMatrix
open Frodo.KEM (Profile)
open private Public.measure Public.measure_win from SecurityProofs.Quantum.RewindIND
open private GHSFrodo.Reprogram.mass_formula from SecurityProofs.GHSFrodo.QueryPlan
open private Figure5QuantumMonitorIND.bit from SecurityProofs.Quantum.Figure5.QuantumMonitorIND
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

structure Monitor (p : Profile) (I : Type) [Fintype I] where
  code : Circuit p I
  initial : I
  hits : Finset I

namespace Monitor
variable {p : Profile} {I Z J M : Type} [Fintype I] [Fintype Z]
    (B : Monitor p I) (T : Table p)

def execute (j : ℕ) := B.code.amplify B.initial B.hits j

def trial (j : ℕ) : PMF Bool :=
  Public.measure B.hits ((B.execute j).run T (EuclideanSpace.single B.initial 1))
    (by simp)

def output : Public.Mode → PMF Bool
  | .once => B.trial T 0
  | .amplified L hL =>
    letI : NeZero L := ⟨hL.ne'⟩
    (flat (Fin L)).bind fun j => B.trial T j.val

private theorem bit_eq {x y : ℝ} {hx : x ∈ Set.Icc (0:ℝ) 1}
    {hy : y ∈ Set.Icc (0:ℝ) 1} (eq : x = y) :
    Figure5QuantumMonitorIND.bit x hx = Figure5QuantumMonitorIND.bit y hy := by
  cases eq
  rfl

private theorem measure_eq {E : Finset I} {v : State I} {hv : ‖v‖ = 1}
    {F : Finset Z} {w : State Z} {hw : ‖w‖ = 1}
    (eq : QROM.acceptMass E v = QROM.acceptMass F w) :
    Public.measure E v hv = Public.measure F w hw :=
  bit_eq (hx := ⟨QROM.acceptMass_nonneg .., QROM.acceptMass_le_one _ _ hv⟩)
    (hy := ⟨QROM.acceptMass_nonneg .., QROM.acceptMass_le_one _ _ hw⟩) eq

theorem trial_win (j : ℕ) : Hybrid.win (B.trial T j) =
    QROM.acceptMass B.hits (RewindAmplify.amplified (B.code.run T) B.initial B.hits j) := by
  rw [trial, Public.measure_win, execute, Circuit.amplify_run]

theorem readout (P : Public.Plan Z J M) (m : J → M)
    (ok : Hybrid.win (B.output T .once) = Hybrid.win (Public.readout P m .once))
    (mode : Public.Mode) :
    B.output T mode = Public.readout P m mode := by
  let E := Flag.hits (Fin (P.steps m).length) Z
  let U := Flag.monitorU (P.steps m) P.U
  rw [output, trial_win, Public.readout, Public.measure_win] at ok
  change QROM.acceptMass B.hits (prepared _ _) =
    QROM.acceptMass E (prepared U (none,P.initial)) at ok
  have equal (j : ℕ) : B.trial T j = Public.measure E
      (RewindAmplify.amplified U (none,P.initial) E j) (amplified_norm ..) := by
    unfold trial
    apply measure_eq
    rw [execute, Circuit.amplify_run, GHSFrodo.Reprogram.mass_formula,
        GHSFrodo.Reprogram.mass_formula, ok]
  cases mode with
  | once => exact equal 0
  | amplified L hL =>
    let : NeZero L := ⟨hL.ne'⟩
    exact congrArg (flat (Fin L)).bind (funext fun j => equal j.val)

/-- A single bound holds before selecting the table, input or iteration. -/
theorem resources {q l w : ℕ} (hq : B.code.queries ≤ q) (hl : B.code.locals ≤ l)
    (hw : Storage.bits I ≤ w) (mode : Public.Mode) (j : Fin (Meter.draws mode))
    (xp lp scratch : ℕ) :
    (B.execute j).queries ≤ (2 * Meter.draws mode - 1) * q ∧
    (B.execute j).charge xp lp ≤ work (Meter.draws mode) q l xp lp ∧
    Nonempty (I ↪ (Fin (space w scratch - scratch) → Bool)) := by
  refine ⟨?_, (B.code.worst_work B.initial B.hits j xp lp).trans ?_, ?_⟩
  · rw [execute, Circuit.amplify_queries]
    exact Nat.mul_le_mul (by omega) hq
  · unfold work
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right xp hq) (Nat.mul_le_mul_right lp hl))) _
  · rw [Storage.encoding, space, Nat.add_sub_cancel]
    exact hw

end Monitor
end
end Frodo.Security.Shared
