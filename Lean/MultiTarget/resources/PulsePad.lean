import PulseMux
import StagePad
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}

open QuantumChallengeCell Control Control.Structural Stage
variable {Y Z M : Type} [Fintype Y] {msg : Z → J → M} {H : ℕ}
attribute [local instance 2000] Classical.typeDecidableEq

theorem pad_id (e : Y) (x : Space I Y n) : pad e n n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih x.2)

theorem pad_work (e : Y) (U : Unitary I) (le : n ≤ H) :
    Along (pad e n H) (liftGate Y U n) (liftGate Y U H) := by
  induction n generalizing H with
  | zero =>
    induction H with
    | zero =>
      intro s t eq x
      have ht : t = s := by ext i; exact eq i
      rw [ht]; rfl
    | succ H ih =>
      intro s t h x
      exact ih (Nat.zero_le _) s (Control.row t e) h x
  | succ n ih =>
    cases H with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ H =>
      intro s t h x
      exact ih (Nat.le_of_succ_le_succ le) (Control.row s x.1)
        (Control.row t x.1) (fun y => h (x.1,y)) x.2

theorem pad_record (e : Y) (f : I → Y) (le : n ≤ H) :
    Along (pad e (n+1) (H+1)) (record e f n) (record e f H) := by
  intro s t h x
  change t (Equiv.swap e (f (visible I Y H (pad e n H x.2))) x.1,pad e n H x.2) =
    s (Equiv.swap e (f (visible I Y n x.2)) x.1,x.2)
  rw [pad_visible e x.2 le]
  exact h (Equiv.swap e (f (visible I Y n x.2)) x.1,x.2)

theorem pad_tick (e : Y) (g : Tree I J M Y Z msg) (fit : g.Fits n q k) (le : n ≤ H)
    (A : Pass) (i : ℕ) :
    Along (pad e n H) ((tick g n A i).eval e) ((tick g H A i).eval e) := by
  induction g generalizing n H q A i with
  | done => exact fun _ _ eq => eq
  | gate v t ih =>
    cases i with
    | zero =>
      by_cases h : A = .boot
      · simp only [tick,h,ite_true,Inst.eval]
        exact pad_work _ _ le
      · simp only [tick,h,ite_false,Inst.eval]
        exact fun _ _ eq => eq
    | succ i => exact ih fit le A i
  | probe v _ _ t ih =>
    cases i with
    | zero =>
      rcases A with _|_|(_|a)|(_|a)
      all_goals first | exact fun _ _ eq => eq | exact pad_work _ _ le
    | succ i => exact ih fit.2.2 le (advance A) i
  | split f a ih =>
    obtain ⟨lt,arms⟩ := fit
    cases n with
    | zero => exact (Nat.lt_irrefl _ lt).elim
    | succ n =>
      cases H with
      | zero => exact (Nat.not_succ_le_zero _ le).elim
      | succ H =>
        have bound := Nat.le_of_succ_le_succ le
        cases i with
        | zero =>
          by_cases h : A = .boot
          · simp only [tick,h,ite_true,Inst.eval]
            exact pad_record e f bound
          · simp only [tick,h,ite_false,Inst.eval]
            exact fun _ _ eq => eq
        | succ i =>
          intro s t h x
          exact ih x.1 (arms x.1) bound A i (Control.row s x.1)
            (Control.row t x.1) (fun y => h (x.1,y)) x.2

open Physical
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def rawFrame (h : Tape p) (T : Table p) (w q k : ℕ) (x : Label p w (2*q)) :
    Register p (rawWidth p w q k) :=
  Fetch.view p _ (innerWidth p w q k)
    (Fetch.saved (MatrixOracle.index p) h T,(baseLayout p w q k le_rfl).label x)

theorem raw_pad_eq (h : Tape p) (T : Table p) (le : n ≤ 2*q) (x : Label p w n) :
    Detect.extend (rawFrame h T w q k (pad (Physical.emptyEntry p w) n (2*q) x)) =
      (frame h T w q k le).label x := by
  unfold rawFrame
  change _ = Detect.extend (Fetch.view p _ (innerWidth p w q k)
    (Fetch.saved (MatrixOracle.index p) h T,(baseLayout p w q k le).label x))
  have er (a : Entry p w) : records a (2*q) (pad a n (2*q) x) = records a (2*q) x := by
    funext i; simp only [records,pad_history a x le]
  simp only [baseLayout,layout,label,pad_visible _ x le,er]

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
