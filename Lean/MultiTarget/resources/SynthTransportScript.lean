import MonitorAssembly
import MatHeaderAlong
import Mathlib.Data.List.Forall2

/-! A simulation between two scripts on different workspaces. All
hypotheses refer to individual cells and the image of the embedding.
The adjoint sweep and the first-hit flag are handled by compilation. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthTransport
open Frodo Figure5Expansion QuantumPuncture Rewind RewindAmplify Assembly PrivateCoins
open Physical.HeaderGate (Along no_escape)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {p : Profile} {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

open private phase_apply from SecurityProofs.Quantum.Rewind
open private Flag.liftGate Flag.lift_branch Flag.write Flag.write_apply from SecurityProofs.Quantum.RewindFlag

structure CellAlong (h : Tape p) (T : Table p) (e : I → K) (a : Cell p I) (b : Cell p K) : Prop where
  before : Along e (gate h T a.before) (gate h T b.before)
  test : Along e (gate h T a.test) (gate h T b.test)
  oracle : Along e (gate h T a.oracle) (gate h T b.oracle)
  ready : ∀ i, e i ∈ b.ready ↔ i ∈ a.ready

structure Rel (h : Tape p) (T : Table p) (e : I → K) (s : Script p I) (r : Script p K) : Prop where
  initial : r.initial = e s.initial
  boot : Along e (gate h T s.boot) (gate h T r.boot)
  cells : List.Forall₂ (CellAlong h T e) s.cells r.cells
  decide : Along e (gate h T s.decide) (gate h T r.decide)
  event : ∀ i, e i ∈ r.event ↔ i ∈ s.event

variable {h : Tape p} {T : Table p} {e : I → K} {s : Script p I} {r : Script p K}
  {U : Unitary I} {V : Unitary K}

theorem cells_ofFn {n : ℕ} (a : Fin n → Cell p I) (b : Fin n → Cell p K)
    (ok : ∀ i, CellAlong h T e (a i) (b i)) :
    List.Forall₂ (CellAlong h T e) (List.ofFn a) (List.ofFn b) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact .nil
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (ok 0) (ih _ _ fun i => ok i.succ)

theorem adjoint (ok : Along e U V) : Along e U.symm V.symm := by
  intro x y agree i
  let z : State I := WithLp.toLp 2 fun j => V.symm y (e j)
  have eq := ok z (V.symm y) (fun _ => rfl)
  rw [LinearIsometryEquiv.apply_symm_apply] at eq
  have h : x = U z := by ext j; exact (agree j).symm.trans (eq j)
  rw [h,LinearIsometryEquiv.symm_apply_apply]

theorem phase_along {A : Finset I} {B : Finset K} (mem : ∀ i, e i ∈ B ↔ i ∈ A) :
    Along e (phase A) (phase B) := by
  intro x y agree i
  simp only [phase_apply,mem,agree]

def flagged (e : I → K) (J : Type) : Flag.Joint J I → Flag.Joint J K :=
  fun x => (x.1,e x.2)

theorem lift_along (J : Type) [Fintype J] (ok : Along e U V) :
    Along (flagged e J) (Flag.liftGate U) (Flag.liftGate V) := by
  rintro x y agree ⟨j,i⟩
  change Flag.branch (Flag.liftGate V y) j (e i) = Flag.branch (Flag.liftGate U x) j i
  rw [Flag.lift_branch,Flag.lift_branch]
  exact ok _ _ (fun k => agree (j,k)) i

theorem write_along {A : Finset I} {B : Finset K} (mem : ∀ i, e i ∈ B ↔ i ∈ A)
    (j : J) : Along (flagged e J) (Flag.write A j) (Flag.write B j) := by
  rintro x y agree ⟨k,i⟩
  change Flag.branch (Flag.write B j y) k (e i) = Flag.branch (Flag.write A j x) k i
  simp only [Flag.write_apply,mem]
  split
  · exact agree (Equiv.swap none (some j) k,i)
  · exact agree (k,i)

structure InsAlong (h : Tape p) (T : Table p) (e : I → K)
    (a : Instruction p I) (b : Instruction p K) : Prop where
  pre : Along e (gate h T a.pre) (gate h T b.pre)
  post : Along e (gate h T a.post) (gate h T b.post)
  event : ∀ i, e i ∈ b.event ↔ i ∈ a.event

variable {a : Cell p I} {b : Cell p K}

theorem CellAlong.forward (ok : CellAlong h T e a b) : InsAlong h T e a.forward b.forward :=
  ⟨ok.before.then_gate ok.test,(adjoint ok.test).then_gate ok.oracle,ok.ready⟩

theorem CellAlong.reverse (ok : CellAlong h T e a b) : InsAlong h T e a.reverse b.reverse :=
  ⟨(adjoint ok.oracle).then_gate ok.test,(adjoint ok.test).then_gate (adjoint ok.before),ok.ready⟩

theorem Rel.middle (ok : Rel h T e s r) : InsAlong h T e s.middle r.middle :=
  ⟨(ok.decide.then_gate (phase_along ok.event)).then_gate (adjoint ok.decide),
    fun _ _ eq => eq,fun _ => by simp [Script.middle]⟩

theorem Rel.instructions (ok : Rel h T e s r) :
    List.Forall₂ (InsAlong h T e) s.instructions r.instructions :=
  List.rel_append (List.rel_map (fun _ _ h => h.forward) ok.cells)
    (.cons ok.middle (List.rel_map (fun _ _ h => h.reverse) (List.rel_reverse ok.cells)))

theorem InsAlong.emit {a : Instruction p I} {b : Instruction p K}
    (ok : InsAlong h T e a b) (n j : ℕ) : Along (flagged e (Fin (2*n+1)))
      (gate h T (a.emit n j)) (gate h T (b.emit n j)) := by
  rw [emit_run,emit_run]
  exact ((lift_along _ ok.pre).then_gate (write_along ok.event _)).then_gate (lift_along _ ok.post)

theorem circuit_along {as : List (Instruction p I)} {bs : List (Instruction p K)}
    (ok : List.Forall₂ (InsAlong h T e) as bs) (n j : ℕ) : Along (flagged e (Fin (2*n+1)))
      (gate h T (circuit n as j)) (gate h T (circuit n bs j)) := by
  induction ok generalizing j with
  | nil => exact fun _ _ eq => eq
  | cons first _ ih => exact (first.emit n j).then_gate (ih (j+1))

theorem Rel.compile (ok : Rel h T e s r) (n : ℕ) : Along (flagged e (Fin (2*n+1)))
    (gate h T (s.compile n).program) (gate h T (r.compile n).program) := by
  change Along _ (((s.boot.reserve (Option (Fin (2*n+1)))).lower h |>.run T).trans
    (gate h T (circuit n s.instructions 0)))
    (((r.boot.reserve (Option (Fin (2*n+1)))).lower h |>.run T).trans
    (gate h T (circuit n r.instructions 0)))
  rw [Program.reserve_flag,Program.reserve_flag]
  exact (lift_along _ ok.boot).then_gate (circuit_along ok.instructions n 0)

end
end Frodo.Security.SeedOnly.UniformGate.SynthTransport
