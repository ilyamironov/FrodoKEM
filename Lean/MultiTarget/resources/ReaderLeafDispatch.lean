import ReaderLeafRespond
import ReaderEngine

/-! Dispatch a branch by its four unbounded instruction kinds. All
other cases, including response and restore, use the mounted board.
The target is the chosen circuit in the actual unrestricted backend. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k d : ℕ} {U C W : ℕ → ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)

def branch (n : ℕ) (_ : Packet p (U n) (C n)) (r : List ℕ) :=
  decode (chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r))

def args (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :=
  Leaf.operands ((branch a n x r).map Prod.fst)

def operandReaders :
    Leaf.Decoded (packetInput p U C true) 1 (fun n => Radix.localGate p (W n+1)) (args a) := by
  let t := instructionNumber a sz (j:=fun _ _ => atReg 0) (d:=1) (Counter.reg ⟨0,by decide⟩)
  refine Leaf.readOperands a sz (v:=fun n x r => (branch a n x r).map Prod.fst)
    ⟨t.counter.congr ?_⟩
  intro n x r _
  unfold branch decode
  cases chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r) <;> rfl

def recordReader : Counter (packetInput p U C true) 1
    (fun n x r => ((branch a n x r).map Prod.snd).getD 0) :=
  (recordNumber a sz (j:=fun _ _ => atReg 0) (d:=1) (Counter.reg ⟨0,by decide⟩)).congr (by
    intro n x r _
    unfold branch decode
    cases chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r) <;> rfl)

def isBoard : Pulse.Output p w u → Bool
  | some (.gate _,_) | some (.observe _,_) | some (.select _ _,_) | some (.saveReply,_) => false
  | _ => true

def boardTest : Read (packetInput p U C true) 1 (fun n x r => isBoard (branch a n x r)) := by
  let v := operandReaders a sz
  let t := v.gate.present.pair (v.observe.present.pair (v.select.pair v.save))
  refine (t.map fun b => !(b.1 || b.2.1 || b.2.2.1.isSome || b.2.2.2)).congr ?_
  intro n x r _
  unfold args
  rcases branch a n x r with _ | ⟨g,i⟩
  · rfl
  · cases g <;> rfl

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem boardFits (n : ℕ) : Pulse.Fixed.room p ≤ (full p).room a sz n :=
  (Nat.le_add_left _ _).trans (spacious a sz (full p).bits n)

variable [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]

def workReader : Counter (packetInput p U C true) d (fun n _ _ => W n) :=
  (Counter.unary a.widthGen 1).congr (fun _ _ _ _ => one_mul _)

def clockReader : Counter (packetInput p U C true) d (fun n _ _ => a.uniform.time n) :=
  (Counter.unary a.boundGen 1).congr (fun _ _ _ _ => one_mul _)

def boardFields (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :=
  Leaf.board (W n) (a.uniform.time n) ((full p).room a sz n) (boardFits a sz n)
    (Leaf.chosen x (branch a n x r))

def mountedReader : Indexed (packetInput p U C true) 1 (missing p) (boardFields a sz) :=
  (Leaf.boardReader (W:=W) (Q:=a.uniform.time) (K:=(full p).room a sz)
    (boardFits a sz) (workReader a) (clockReader a) (signal a sz)
    (Leaf.boardKeyAt sz (v:=branch a) (operandReaders a sz))).congr
      (fun n x r _ => congrArg
        (Leaf.board (W n) (a.uniform.time n) ((full p).room a sz n) (boardFits a sz n))
        (Leaf.selectedTable x (branch a n x r)))

theorem board_agrees (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (ok : isBoard (branch a n x r) = true) :
    boardFields a sz n x r = (leaf a sz n x r).map fields := by
  unfold boardFields branch leaf at *
  revert ok
  rcases chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r) with _|⟨g,i⟩ <;> intro ok
  · rfl
  · cases g with
    | gate _ | observe _ | select _ _ | saveReply => exact (Bool.false_ne_true ok).elim
    | _ => rfl

def fixedReader : Indexed (packetInput p U C true) 1 (missing p)
    (fun n x r => if isBoard (branch a n x r) then (leaf a sz n x r).map fields else []) :=
  (Indexed.choose (boardTest a sz) (mountedReader a sz) Indexed.nil).congr (by
    intro n x r _
    split
    · exact board_agrees a sz n x r (by assumption)
    · rfl)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
