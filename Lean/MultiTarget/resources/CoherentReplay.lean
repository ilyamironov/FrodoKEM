import PackedEvalInput
import DispatchAdaptiveCorrect
import DispatchAdaptiveStable
import PulseCheck

/-! The clock looks at public slots and recorded outcomes only. In
particular a continuing post-query path uses the recorded reply. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}

variable [NeZero u] (d : Public p u c)

def effect (op : Opcode p) (r : Cursors p w u) (s : Store p u c) (A : Pass) (i : ℕ) :=
  let g := dispatch r op
  Pulse.route A i (s.log.head?,s.log.tail.head?) (refused s.head g) g

def scan : List (Opcode p) → State p w u c → Pass → ℕ → ℕ → Output p w u
  | [], _, _, _, _ => none
  | _::_, .inr _, _, _, _ => none
  | op::ops, .inl (r,s), A, i, l =>
    match effect op r s A i with
    | .inl v => Pulse.emit l v
    | .inr (B,j,m) => scan ops (step d op (.inl (r,s))) B j (l+m)

def select (ops : List (Opcode p)) (A : Pass) (i : ℕ) (xs : List (Tag p)) : Output p w u :=
  scan d ops (beginAt w u c none xs) A i 0

variable (V : View p u c) (ops : List (Opcode p)) (A : Pass) (i : ℕ)

theorem same (y : State p w u c) (l : ℕ) :
    scan (packet V) ops y A i l = Pulse.replay V ops (logical V y) A i l := by
  induction ops generalizing y A i l with
  | nil => rfl
  | cons op ops ih =>
    rcases y with ⟨r,s⟩ | j
    · rw [scan,logical,Pulse.replay]
      rw [show Pulse.pulse A i op (key V op r s.head) = effect op r s A i from rfl]
      cases effect op r s A i with
      | inl v => rfl
      | inr z => obtain ⟨B,j,m⟩ := z; dsimp only; rw [ih,step_ok,logical]
    · rfl

theorem agrees (xs : List (Tag p)) :
    select (w:=w) (packet V) ops A i xs = Pulse.run V w ops A i xs := by
  rw [select,same]
  rfl

open QuantumChallengeCell PrivateCoins Assembly MatrixOracle Routed RewindAmplify Wire
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem safe (w : ℕ) : Pulse.Safe 0 (select (w:=w) (packet V) ops A i) := by
  rw [funext (agrees (w:=w) V ops A i)]
  exact Pulse.safe_run V ops w A i

theorem column (T : Table p) (g : G₁ p) (v : Field p) (x : Physical.Label p w n)
    (e : Physical.Entry p w) :
    (Pulse.meaning V T g v (select (packet V) ops A i (tags n x))).eval e n
      (EuclideanSpace.single x 1) =
      (tick ((Transport.realize V (source u c T g ops w) []).lower v) n A i).eval e
        (EuclideanSpace.single x 1) := by
  rw [agrees]
  exact Pulse.run_column V T g v ops A i x e

variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users l) cap) (h : Tape p) (T : Table p)

theorem generated_column (x : Physical.Label p (work l) n) :
    let V := Stage.context z h T
    let e := Physical.emptyEntry p (work l)
    let cmd := select (w:=work l) (rows z) (output a l z.1.keys) A i (tags n x)
    (Pulse.meaning V T (splitTape p h).1 (Classical.arbitrary _) cmd).eval e n
      (EuclideanSpace.single x 1) =
      (tick (Joint.programs a l cap z h T).tree n A i).eval e (EuclideanSpace.single x 1) := by
  intro V e cmd
  unfold cmd
  rw [rows_packet z h T,agrees,Pulse.generated_correct,Pulse.eval_seek]
  exact Control.Structural.select_eq e _ x

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
