import SynthFieldSelection
import DispatchAdaptiveRows

/-! Every record write emitted by the actual adaptive replay has a live
slot, even when the history has less than the maximum allocated depth. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind
open Source Source.Adaptive.Readout
open Control.Structural (Pass Inst)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w q k c d : ℕ}

theorem seek_bound {I Y : Type} [Fintype I] [Fintype Y] (g : Inst I Y d)
    (x : Control.Space I Y d) (offset j : ℕ) (f : I → Y)
    (h : Pulse.seek offset g x = .save j f) : j < offset+d := by
  induction g generalizing offset with
  | nop | work => simp [Pulse.seek] at h
  | save =>
    simp only [Pulse.seek,Pulse.Result.save.injEq] at h
    omega
  | fork a ih =>
    have step := ih x.1 x.2 (offset+1) h
    omega

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable [NeZero u] (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p)
  (ops : List (Opcode p)) (A : Pass) (i : ℕ) (x : Physical.Label p w d)

include T g b

theorem slot_bound (v : Pulse.Code p w u) (j : ℕ) (writes : v.writes)
    (h : Pulse.run V w ops A i (tags d x) = some (v,j)) : j < d := by
  have e := Pulse.run_correct V T g b ops A i x
  rw [h] at e
  cases v <;> simp only [Pulse.Code.writes] at writes
  all_goals
    simp only [Pulse.meaning,Pulse.Code.meaning] at e
    have step := seek_bound _ _ _ _ _ e.symm
    simpa using step

theorem save_present (j : ℕ) (h : Pulse.run V w ops A i (tags d x) = some (.saveReply,j))
    (hk : need p w ≤ k) (le : d ≤ 2*q) :
    ∃ r : Fin d, r.val = j ∧ (savePlan p w q k hk le j).ops =
      BitRecord.reply p w (addressWidth p) (2*(q+q)) (Fin.castLE le r) (room q hk) := by
  have hj := slot_bound V T g b ops A i x .saveReply j trivial h
  exact ⟨⟨j,hj⟩,rfl,by simp only [savePlan,record,dite_eq_left hj]⟩

theorem selection_present (user : Fin u) (ct : Cipher p) (j : ℕ)
    (h : Pulse.run V w ops A i (tags d x) = some (.select user ct,j))
    (hk : need p w ≤ k) (le : d ≤ 2*q) (a : Option (Derive p)) :
    ∃ r : Fin d, r.val = j ∧ (selectionPlan p w q k hk le j a).ops =
      BitRecord.mounted p (Source.Translate.width p w)
        (Physical.tableWidth p (addressWidth p) (2*(q+q))) (constant p w (.inl (.inr a)))
        (Fin.castLE le r) (room q hk) := by
  have hj := slot_bound V T g b ops A i x (.select user ct) j trivial h
  exact ⟨⟨j,hj⟩,rfl,by simp only [selectionPlan,write,dite_eq_left hj]⟩

end
end Frodo.Security.SeedOnly.UniformGate.SynthField
