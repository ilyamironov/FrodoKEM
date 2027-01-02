import CoherentGuardGate

/-! Observation at any logical record depth and idle actions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Common
open QuantumChallengeCell QuantumSparseStorage.SlotGates Physical
open WidePort.Sparse.Turn (plan)
open BitSparse.Packed (Step reserveSize meaning)
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance


namespace Direct

open Source Source.Adaptive Source.Adaptive.Readout
open Figure5MeasuredMulti Figure5MixtureSecurity Games
variable {u c : ℕ}


open Physical.HistoryGate

def idleStep (p : Profile) (w d : ℕ) : Step p w d := ⟨[],false⟩

def observeStep {p : Profile} (d j : ℕ) (i : Fin (w+1)) : Step p w d :=
  if lt : j < d then
    ⟨[.save (Observation.Record.Sparse.result p w) (Fin.natAdd (Translate.spill p) i)
      ⟨j,lt⟩],false⟩
  else idleStep p w d

theorem idleStep_size (p : Profile) (w d : ℕ) :
    (idleStep p w d).commands.length = 0 := rfl

theorem observeStep_size {p : Profile} (d j : ℕ) (i : Fin (w+1)) :
    (observeStep (p:=p) d j i).commands.length ≤ 1 := by
  unfold observeStep
  split
  · exact le_rfl
  · exact Nat.zero_le _

section
variable {I Y : Type} [Fintype I] [Fintype Y] (z : Y) (f : I → Y)

theorem work_idle (d : ℕ) (U : Unitary I) (h : U = LinearIsometryEquiv.refl ℂ _) :
    Control.liftGate Y U d = LinearIsometryEquiv.refl ℂ _ := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change act (B:=Control.Space I Y d) (fun _ : Y => Control.liftGate Y U d) = _
    rw [ih]
    apply LinearIsometryEquiv.ext
    intro ψ
    ext ⟨y,i⟩
    rfl

attribute [local instance 2000] Classical.typeDecidableEq

theorem save_here (d : ℕ) (i : Fin d) :
    (Physical.HistoryGate.save f d i).eval z = Pulse.saveAt z f i.val d := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    intro j
    simp only [Physical.HistoryGate.save,Fin.cases_succ,Control.Structural.Inst.eval,
      Fin.val_succ,Pulse.saveAt,ih]
    rfl

theorem save_past (d j : ℕ) (le : d ≤ j) :
    Pulse.saveAt z f j d = LinearIsometryEquiv.refl ℂ _ := by
  induction d generalizing j with
  | zero => cases j <;> rfl
  | succ d ih =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ j =>
      rw [Pulse.saveAt,ih j (Nat.succ_le_succ_iff.mp le)]
      apply LinearIsometryEquiv.ext
      intro ψ
      ext ⟨y,i⟩
      rfl
end

variable (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p) (h : PrivateCoins.Tape p)

theorem observeStep_eq (d j : ℕ) (i : Fin (w+1)) :
    BitSparse.Packed.meaning w h T (observeStep d j i) =
      (Pulse.meaning V T g b (some (.observe i,j))).eval (Physical.emptyEntry p w) d := by
  let f : Physical.Base p w → Physical.Entry p w :=
    fun x => .inl (.inl (Source.blank p w (x.2.1.2.2.2 i)))
  have obs : observed (Observation.Record.Sparse.result p w)
      (Fin.natAdd (Translate.spill p) i) = f := by
    funext x
    simp only [observed,Observation.Record.Sparse.result,
      Translate.reorder,Translate.extend,Equiv.trans_apply,Equiv.coe_fn_mk,Physical.Suffix.high]
    rfl
  change _ = Pulse.saveAt _ f j d
  unfold observeStep
  split
  · rename_i hj
    rw [← save_here (Physical.emptyEntry p w) f d ⟨j,hj⟩,← obs]
    rfl
  · rw [save_past _ _ _ _ (by omega)]
    rfl

theorem none_eq (w d : ℕ) :
    BitSparse.Packed.meaning w h T (idleStep p w d) =
      (Pulse.meaning V T g b none).eval (Physical.emptyEntry p w) d := rfl

theorem requestPre_eq (w d j : ℕ) :
    BitSparse.Packed.meaning w h T (idleStep p w d) =
      (Pulse.meaning V T g b (some (.requestPre,j))).eval (Physical.emptyEntry p w) d := by
  rw [Pulse.meaning,Pulse.Code.meaning,Pulse.Result.eval]
  symm
  apply work_idle
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  rfl

theorem lanePre_eq (w d j : ℕ) :
    BitSparse.Packed.meaning w h T (idleStep p w d) =
      (Pulse.meaning V T g b (some (.lanePre,j))).eval (Physical.emptyEntry p w) d := by
  rw [Pulse.meaning,Pulse.Code.meaning,Pulse.Result.eval]
  symm
  apply work_idle
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  rfl

theorem launch_eq (w d j : ℕ) :
    BitSparse.Packed.meaning w h T (idleStep p w d) =
      (Pulse.meaning V T g b (some (.launch,j))).eval (Physical.emptyEntry p w) d := by
  rw [Pulse.meaning,Pulse.Code.meaning,Pulse.Result.eval]
  symm
  apply work_idle
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  rfl

end Direct
end Common
end
end Frodo.Security.SeedOnly.UniformGate.Wide
