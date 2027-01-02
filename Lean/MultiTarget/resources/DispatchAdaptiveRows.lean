import DispatchAdaptiveCorrect
import DispatchAdaptiveStable
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open Control.Structural (Pass Inst tick)
open QuantumChallengeCell

section
variable {I Y : Type} [Fintype I] [Fintype Y]
attribute [local instance 2000] Classical.typeDecidableEq

theorem seek_row (z : Y) (g : Inst I Y n) (x : Control.Space I Y n)
    (s : State (Control.Space I Y n)) :
    (seek 0 g x).eval z n s x = g.eval z s x := by
  rw [eval_seek]
  induction g with
  | nop | work | save => rfl
  | fork a ih => exact ih x.1 x.2 (Control.row s x.1)
end

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem lift_restrict (U : Unitary (Physical.Base p w)) (x : Physical.Label p w n)
    (s t : State (Physical.Label p w n))
    (h : ∀ y, tags n y = tags n x → s y = t y) :
    Control.liftGate (Physical.Entry p w) U n s x =
      Control.liftGate (Physical.Entry p w) U n t x := by
  induction n with
  | zero => rw [show s = t by ext y; exact h y rfl]
  | succ n ih =>
    refine ih x.2 (Control.row s x.1) (Control.row t x.1) ?_
    intro y eq
    exact h (x.1,y) (congrArg (List.cons (compress x.1)) eq)

theorem save_restrict (z : Physical.Entry p w) (f : Physical.Base p w → Physical.Entry p w)
    (r : ℕ) (x : Physical.Label p w n) (s t : State (Physical.Label p w n))
    (h : ∀ y, (tags n y).take r = (tags n x).take r → s y = t y) :
    saveAt z f r n s x = saveAt z f r n t x := by
  induction n generalizing r with
  | zero => rw [saveAt]; exact h x rfl
  | succ n ih =>
    cases r with
    | zero => rw [show s = t by ext y; exact h y rfl]
    | succ r =>
      refine ih r x.2 (Control.row s x.1) (Control.row t x.1) ?_
      intro y eq
      exact h (x.1,y) (congrArg (List.cons (compress x.1)) eq)

variable (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p)
variable [NeZero u] (ops : List (Opcode p))

theorem run_row (A : Pass) (i : ℕ) (x : Physical.Label p w n) (z : Physical.Entry p w)
    (s : State (Physical.Label p w n)) :
    (meaning V T g b (run V w ops A i (tags n x))).eval z n s x =
      (tick ((Transport.realize V (source u c T g ops w) []).lower b) n A i).eval z s x := by
  rw [run_correct]
  exact seek_row z _ x s

theorem run_restrict (A : Pass) (i : ℕ) (x : Physical.Label p w n) (z : Physical.Entry p w)
    (s t : State (Physical.Label p w n))
    (h : ∀ y, run V w ops A i (tags n y) = run V w ops A i (tags n x) → s y = t y) :
    (meaning V T g b (run V w ops A i (tags n x))).eval z n s x =
      (meaning V T g b (run V w ops A i (tags n x))).eval z n t x := by
  have lift (U : Unitary (Physical.Base p w)) :=
    lift_restrict U x s t (fun y eq => h y (congrArg (run V w ops A i) eq))
  rcases hit : run V w ops A i (tags n x) with _|⟨k,r⟩
  · exact h x rfl
  have save (f : Physical.Base p w → Physical.Entry p w) (wr : k.writes) :
      saveAt z f r n s x = saveAt z f r n t x := by
    apply save_restrict
    intro y eq
    apply h y
    rw [hit]
    exact (safe_run V ops w A i (tags n x) k r wr hit).2 (tags n y)
      ((tags_length x).trans (tags_length y).symm) eq.symm
  cases k with
  | observe | select | saveReply => exact save _ trivial
  | _ => exact lift _

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
