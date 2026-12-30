import MonitorSteps

/-! Denotation of the emitted program, including the first-hit register.
The only equality hypotheses used below concern individual operations. -/
namespace Frodo.Security.SeedOnly.Assembly
open QuantumPuncture QuantumPuncture.Rewind SparseDB RewindAmplify
open Frodo Figure5Expansion PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
variable {p : Profile} {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
open private Flag.liftGate from SecurityProofs.Quantum.RewindFlag
open private Public.measure_win from SecurityProofs.Quantum.RewindIND
variable (h : Tape p) (T : Table p) {J M : Type}

def gate (a : Program p K) := (a.lower h).run T

def Instruction.layer (a : Instruction p K) : Layer K :=
  ⟨gate h T a.pre, gate h T a.post, gate h T a.post, a.event, by simp⟩

theorem emit_run (a : Instruction p K) (t j : ℕ) :
    gate h T (a.emit t j) = Flag.step (a.layer h T) (Fin.ofNat (2*t+1) j) := by
  simp only [gate,Instruction.emit,Program.lower,Shared.Circuit.run,Program.reserve_flag,
    Flag.step,Instruction.layer]

theorem circuit_run (t : ℕ) (xs : List (Instruction p K)) (j : ℕ) :
    gate h T (circuit t xs j) = Flag.circuit (xs.map (Instruction.layer h T))
      (fun i => Fin.ofNat (2*t+1) (j+i.val)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    change (gate h T (x.emit t j)).trans (gate h T (circuit t xs (j+1))) = _
    rw [emit_run,ih, List.map_cons,Flag.circuit]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1]

private theorem score (t : ℕ) (ys : List (Layer K)) (length : ys.length = 2*t+1)
    (U : Unitary K) (i : K) :
    QROM.acceptMass (Flag.hits _ _) (prepared ((Flag.liftGate U).trans
      (Flag.circuit ys (fun j => Fin.ofNat (2*t+1) (0+j.val)))) (none,i)) =
      find ys (prepared U i) := by
  suffices ∀ n, ys.length = n → ∀ e : Fin ys.length → Fin n,
      (∀ j, (e j).val = j.val) →
      QROM.acceptMass (Flag.hits _ _) (prepared ((Flag.liftGate U).trans (Flag.circuit ys e))
        (none,i)) = find ys (prepared U i) by
    apply this _ length
    intro j
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show j.val < 2*t+1 from length ▸ j.isLt)]
  intro n hn e eq
  subst n
  have he : e = id := funext fun j => Fin.ext (eq j)
  subst e
  exact Flag.monitor_mass _ _ _

theorem Script.run (s : Script p K) {t : ℕ} (len : s.cells.length = t) :
    Hybrid.win (((s.compile t).atTape h).output T .once) =
    find (s.instructions.map (Instruction.layer h T)) (prepared (gate h T s.boot) s.initial) := by
  rw [Shared.Monitor.output,Shared.Monitor.trial_win]
  change QROM.acceptMass (Flag.hits _ _) (prepared
    (((s.boot.reserve (Option (Fin (2*t+1)))).lower h |>.run T).trans
      (gate h T (circuit t s.instructions 0))) (none,s.initial)) = _
  rw [Program.reserve_flag, circuit_run]
  apply score
  simp only [instructions,List.length_map,List.length_append,List.length_cons,List.length_reverse,len]
  omega

theorem Cell.backward (x : Cell p K) :
    x.reverse.layer h T = inverseLayer (x.forward.layer h T) := by
  simp only [reverse,forward,Instruction.layer,gate,Program.lower,Shared.Circuit.run,
    inverseLayer,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.symm_symm]
  congr 1
  ext v
  simp

theorem Script.act (s : Script p K) (v : State K) :
    next (s.middle.layer h T) v =
    (((gate h T s.decide).trans (phase s.event)).trans (gate h T s.decide).symm) v := by
  ext i
  simp [next,middle,Instruction.layer,gate,Program.lower,Shared.Circuit.run,keep]

theorem Script.layers (s : Script p K) :
    s.instructions.map (Instruction.layer h T) =
      let xs := s.cells.map (fun a => a.forward.layer h T)
      xs ++ s.middle.layer h T :: backward xs := by
  simp [instructions,backward,List.map_reverse,Function.comp_def,Cell.backward]

end
end Frodo.Security.SeedOnly.Assembly
