import StageFormula

/-! The physical bank uses a bound on the number of records. Padding
past the attained height leaves all reachable and unreachable tests exact. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

section
open Control Control.Structural
variable {I J M Y Z : Type} {msg : Z → J → M}

def pad (e : Y) : (n H : ℕ) → Space I Y n → Space I Y H
  | 0, H, x => Prep.start e x H
  | n+1, 0, x => visible _ _ (n+1) x
  | n+1, H+1, x => (x.1, pad e n H x.2)

theorem pad_visible (e : Y) (x : Space I Y n) (le : n ≤ H) :
    visible _ _ H (pad e n H x) = visible _ _ n x := by
  induction n generalizing H with
  | zero => exact Physical.visible_start e x H
  | succ n ih =>
    cases H with
    | zero => omega
    | succ H => exact ih x.2 (Nat.le_of_succ_le_succ le)

theorem pad_history (e : Y) (x : Space I Y n) (le : n ≤ H) (i : ℕ) :
    Physical.history e H (pad e n H x) i = Physical.history e n x i := by
  induction n generalizing H i with
  | zero => exact Physical.history_start e x H i
  | succ n ih =>
    cases H with
    | zero => omega
    | succ H =>
      cases i with
      | zero => rfl
      | succ i => exact ih x.2 (Nat.le_of_succ_le_succ le) i

theorem test_pad [Fintype I] (m : J → M) (e : Y) (t : Tree I J M Y Z msg)
    (fit : t.Fits n q k) (le : n ≤ H) (x : Space I Y n) (i : Option ℕ) :
    test m t H i (pad e n H x) ↔ test m t n i x := by
  induction t generalizing n q H i with
  | done => rw [test,test,pad_visible e x le]
  | gate _ _ ih => rw [test,test]; exact ih fit le x i
  | split _ _ ih =>
    rcases fit with ⟨lt,ft⟩
    cases n with
    | zero => omega
    | succ n =>
      cases H with
      | zero => omega
      | succ H =>
        rw [test,test]
        exact ih x.1 (ft x.1) (Nat.le_of_succ_le_succ le) x.2 i
  | probe _ _ _ _ ih =>
    rcases fit with ⟨_,_,ft⟩
    rcases i with _|(_|i)
    · rw [test,test]; exact ih ft le x _
    · rw [test,test,pad_visible e x le]
    · rw [test,test]; exact ih ft le x _
end

theorem raw_pad (h : Tape p) (T : Table p) (b : Field p) (e : Physical.Entry p w)
    (le : n ≤ H) (x : Physical.Label p w n) :
    raw h T b e H (pad e n H x) = raw h T b e H x := by
  funext a
  rcases a with j|j|j|j|j <;>
    simp only [raw,Physical.records,pad_visible e x le,pad_history e x le]
  apply decide_eq_decide.mpr
  simp only [coords,pad_visible e x le]

end
end Frodo.Security.SeedOnly.UniformGate.Stage
