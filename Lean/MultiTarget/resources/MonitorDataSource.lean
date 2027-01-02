import MonitorCursor
import MonitorDataPhase

/-! Phase actions on the source register, including the gate controlled by
a dynamically selected target cursor and arbitrary history labels. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical GHS5

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Structural.Control (ζ)
open private Branch.large from BranchLower
variable {w u c n H : ℕ}

def supports (op : Source.Opcode p) := controlOnly op ∨ op = .t

def phaseOutput (o : Pulse.Output p w u) :=
  o = none ∨ ∃ j l, o = some (.gate (.t j),l)

theorem replay_phase [NeZero u] (V : Source.Adaptive.Readout.View p u c)
    (ops : List (Source.Opcode p)) (ok : ∀ op ∈ ops, supports op)
    (s : Source.Adaptive.Readout.Status p w u c) (A : Pass) (i l : ℕ) :
    phaseOutput (Pulse.replay V ops s A i l) := by
  induction ops generalizing s A i with
  | nil => exact .inl rfl
  | cons op ops ih =>
    have next := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    rcases s with ⟨r,t⟩ | s
    · rw [Pulse.replay]
      rcases ok op List.mem_cons_self with ctl|rfl
      · rw [control_pulse op ctl]
        exact next _ _ _
      · unfold Pulse.pulse
        have e : (Source.Adaptive.Readout.key V .t r t).1 = r := rfl
        rw [e,Source.Adaptive.dispatch]
        by_cases skip : r.skip = true
        · rw [ite_eq_left skip]
          exact next _ _ _
        · rw [ite_eq_right skip]
          cases i with
          | zero =>
            by_cases hb : A = .boot
            · subst A
              exact .inr ⟨r.target,0,rfl⟩
            · simp only [Pulse.route,Pulse.ordinary,ite_eq_right hb]
              exact .inl rfl
          | succ j => exact next _ _ _
    · exact .inl rfl

def target (H : ℕ) (o : Pulse.Output p w u) (j : Fin (w+1)) :=
  Pulse.Payload.encode H o (.inr (.inr (.inl (0,j))))

def workBit (x : Label p w n) (j : Fin (w+1)) :=
  (Control.visible _ _ n x).2.1.2.2.2 j

def weight (H : ℕ) (o : Pulse.Output p w u) (x : Label p w n) :=
  ∏ j, phaseBit (target H o j) (workBit x j)

private theorem lift_at {I Y : Type} [Fintype I] [Fintype Y]
    (U : Unitary I) (f : I → ℂ) (e : ∀ s x, U s x = f x * s x) (n : ℕ)
    (v : State (Control.Space I Y n)) (x : Control.Space I Y n) :
    Control.liftGate Y U n v x = f (Control.visible _ _ n x) * v x := by
  induction n with
  | zero => exact e v x
  | succ n ih =>
    obtain ⟨a,b⟩ := (x : Y × Control.Space I Y n)
    exact ih (WithLp.toLp 2 fun j => v (a,j)) b

private theorem local_at (i : Fin (w+1)) (v : State (Source.Wires p w)) (x : Source.Wires p w) :
    Source.localGate (.t i) v x = (if x.2.2.2 i then ζ else 1) * v x := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Source.view p w)
  have a := Structural.Control.phase i (e v) (Source.view p w x)
  change _ = _ * e v (Source.view p w x) at a
  rw [show e v (Source.view p w x) = v x from by
    change v ((Source.view p w).symm (Source.view p w x)) = v x
    rw [Equiv.symm_apply_apply]] at a
  rw [Source.localGate,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  exact a

private theorem base_at (i : Fin (w+1)) (v : State (Physical.Base p w)) (x : Physical.Base p w) :
    Branch.large _ (Ports.work (Source.localGate (.t i))) v x =
      (if x.2.1.2.2.2 i then ζ else 1) * v x := by
  exact local_at i (WithLp.toLp 2 fun y => v (x.1,y,x.2.2)) x.2.1

theorem source_at (V : Source.Adaptive.Readout.View p u c) (T : Table p) (g : G₁ p)
    (b : Field p) (H : ℕ) (o : Pulse.Output p w u) (ok : phaseOutput o)
    (v : State (Label p w n)) (x : Label p w n) :
    (Pulse.meaning V T g b o).eval (Physical.emptyEntry p w) n v x =
      weight H o x * v x := by
  rcases ok with rfl | ⟨i,l,rfl⟩
  · have zero (j : Fin (w+1)) : target H (u:=u) (p:=p) none j = false := rfl
    simp only [weight,zero,phaseBit,Bool.false_and,Bool.false_eq_true,ite_false,
      Finset.prod_const_one,one_mul]
    rfl
  · have value : weight H (u:=u) (some (.gate (.t i),l)) x =
        (if workBit x i then ζ else 1) := by
      unfold weight
      rw [Finset.prod_eq_single i]
      · simp [target,Pulse.Payload.encode,Pulse.Payload.parts,Pulse.Payload.describe,
          Pulse.Payload.localPart,Pulse.Payload.hot,phaseBit]
      · intro j _ h
        simp [target,Pulse.Payload.encode,Pulse.Payload.parts,Pulse.Payload.describe,
          Pulse.Payload.localPart,Pulse.Payload.hot,phaseBit,h]
      · simp
    rw [value]
    exact lift_at _ _ (base_at (p:=p) i) n v x

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
