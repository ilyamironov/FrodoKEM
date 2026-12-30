import FiniteCoins
import SharedReadout
import SecurityProofs.Quantum.RewindGateDegree
import SecurityProofs.Quantum.LimitedGates

/-! A single code tree for all expansion tables and all private coins.
Only an XOR instruction can inspect the private tape. -/
namespace Frodo.Security.SeedOnly.PrivateCoins
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind SHAKEMatrix Figure5MixtureSecurity GHS25.Selector GHSFrodo
open QuantumLimitedTables (Local)
open Frodo.KEM (Profile)
open private Public.measure_win from SecurityProofs.Quantum.RewindIND
open private Figure5QuantumCPA.atom_bind from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 120000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I R : Type} [Fintype I] [Fintype R] {w : ℕ}

def xorGate (e : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R w) (enc : Field p ↪ QROM.Word w)
    (h : Tape p) : Unitary I :=
  Multiplex.relabel e (Reprogram.controlled (fun _ _ v => enc v) h)

private theorem xor_degree (e : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R w)
    (enc : Field p ↪ QROM.Word w) : Degree.Gate 1 (xorGate e enc) := by
  intro i j
  obtain ⟨⟨a,y,r⟩,rfl⟩ := e.symm.surjective i
  let ψ : State I := EuclideanSpace.single j 1
  have step (h : Tape p) : xorGate e enc h ψ (e.symm (a,y,r)) =
      ψ (e.symm (a,QROM.wordXor y (enc (h a)),r)) := by
    let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    have eq : D (xorGate e enc h ψ) =
        Reprogram.controlled (fun _ _ v => enc v) h (D ψ) := by
      simp only [D, xorGate, Multiplex.relabel, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (fun v : State (QROM.Basis (Figure5QuantumCPA.Addr p) R w) => v (a,y,r)) eq
  change Local _ _ _ (fun h => xorGate e enc h ψ (e.symm (a,y,r)))
  simp_rw [step]
  exact Local.entry {a} (by simp)
    (fun f => ψ (e.symm (a,QROM.wordXor y (enc (f ⟨a,by simp⟩)),r)))

inductive Program (p : Profile) (I : Type) [Fintype I] : Type 1
  | block (a : Shared.Circuit p I)
  | lookup {R : Type} [Fintype R] {w : ℕ}
      (e : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R w) (enc : Field p ↪ QROM.Word w)
  | seq (a b : Program p I)
  | inverse (a : Program p I)

namespace Program
private theorem mean_comm {α β : Type} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β)
    (f : α → β → ℝ) :
    mean μ (fun a => mean ν (fun b => f a b)) = mean ν (fun b => mean μ (fun a => f a b)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def lower (h : Tape p) : Program p I → Shared.Circuit p I
  | .block a => a
  | @Program.lookup _ _ _ R _ w e enc => .fixed (xorGate (R:=R) (w:=w) e enc h)
  | .seq a b => .seq (lower h a) (lower h b)
  | .inverse a => .inverse (lower h a)

def calls : Program p I → ℕ
  | .block _ => 0
  | @Program.lookup _ _ _ _ _ _ _ _ => 1
  | .seq a b => a.calls + b.calls
  | .inverse a => a.calls

theorem degree (a : Program p I) (T : Table p) :
    Degree.Gate a.calls (fun h => (a.lower h).run T) := by
  induction a with
  | block a => exact Degree.Gate.constant (a.run T)
  | lookup e enc => exact xor_degree e enc
  | seq _ _ ha hb => exact ha.trans hb
  | inverse _ ha => exact ha.symm

def monitor (a : Program p I) (i : I) (E : Finset I) (h : Tape p) : Shared.Monitor p I :=
  ⟨a.lower h,i,E⟩

private theorem iter (a : Program p I) (i : I) (E : Finset I) (T : Table p) (j : ℕ) :
    Degree.Gate ((2*j+1)*a.calls) (fun h => ((a.monitor i E h).execute j).run T) := by
  induction j with
  | zero => simp only [mul_zero,zero_add,one_mul]; exact a.degree T
  | succ j ih =>
    have gate := a.degree T
    rw [show (2*(j+1)+1)*a.calls = (2*j+1)*a.calls + (0 + (a.calls + (0 + a.calls))) by ring]
    simp only [monitor, Shared.Monitor.execute, Shared.Circuit.amplify, Shared.Circuit.run] at ih ⊢
    exact ih.trans ((Degree.Gate.constant (phase E)).trans (gate.symm.trans
      ((Degree.Gate.constant (phase {i}ᶜ)).trans gate)))

def total (mode : Public.Mode) (q : ℕ) := (2*Meter.draws mode-1)*q

/-- Count the actual forward and reverse calls on each amplification draw.
No independence between different passes is used. -/
theorem same (a : Program p I) (i : I) (E : Finset I) (T : Table p)
    (q : ℕ) (cap : a.calls ≤ q) (mode : Public.Mode) :
    mean (flat (Coins p (total mode q))) (fun c =>
      Hybrid.win ((a.monitor i E (eval c)).output T mode)) =
    mean (flat (Tape p)) (fun h => Hybrid.win ((a.monitor i E h).output T mode)) := by
  have trial (j : ℕ) (hj : j < Meter.draws mode) :
      mean (flat (Coins p (total mode q))) (fun c =>
        Hybrid.win ((a.monitor i E (eval c)).trial T j)) =
      mean (flat (Tape p)) (fun h => Hybrid.win ((a.monitor i E h).trial T j)) := by
    have low : Local (Figure5QuantumCPA.Addr p) (Field p) (2*total mode q) (fun h => (Hybrid.win ((a.monitor i E h).trial T j) : ℂ)) := by
      simp only [Shared.Monitor.trial, Public.measure_win]
      refine QuantumLimitedTables.mass_degree (total mode q) E (fun h => ((a.monitor i E h).execute j).run T (EuclideanSpace.single i 1)) ?_
      intro k
      exact QuantumLimitedTables.widen (a.iter i E T j k i) (Nat.mul_le_mul (show 2*j+1 ≤ 2*Meter.draws mode-1 by omega) cap)
    exact exact_mean p (i:=inferInstance) (total mode q) (fun h => Hybrid.win ((a.monitor i E h).trial T j)) low
  cases mode with
  | once => exact trial 0 (by simp [Meter.draws])
  | amplified L hL =>
    let : NeZero L := ⟨hL.ne'⟩
    simp only [Shared.Monitor.output,Hybrid.win,Figure5QuantumCPA.atom_bind]
    rw [mean_comm, mean_comm (flat (Tape p))]
    exact congrArg (mean (flat (Fin L))) (funext fun j => trial j.val j.isLt)

end Program
end
end Frodo.Security.SeedOnly.PrivateCoins
