import ReaderCompare
import ReaderOrdinal

/-! The clock occupies a mixed-radix product. Its phase has one block
for each direction and starts with a distinguished off or boot slot.
A step decrements the phase, except that boot resets to off. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

abbrev PhaseBits (b : ℕ) := Bool × Option (Fin (b+1))
abbrev TimeBits (b : ℕ) := PhaseBits b × Fin (b+1) × Fin (b+1)

def phaseNum (b t : ℕ) := t / ((b+1)*(b+1))
def remaining (b t : ℕ) := t % ((b+1)*(b+1)) / (b+1)
def record (b t : ℕ) := t % ((b+1)*(b+1)) % (b+1)

theorem clockParts {b : ℕ} (t : TimeBits b) :
    phaseNum b (Rank.position t) = Rank.position t.1 ∧
    remaining b (Rank.position t) = t.2.1.val ∧
    record b (Rank.position t) = t.2.2.val := by
  have e := split_rank t.1 t.2
  have f := split_rank t.2.1 t.2.2
  simp only [Fintype.card_prod,Fintype.card_fin,Rank.position_fin] at e f
  exact ⟨e.1,(congrArg (· / (b+1)) e.2).trans f.1,(congrArg (· % (b+1)) e.2).trans f.2⟩

def markers (b v : ℕ) :=
  (decide (v = b+2),decide (v = 1),decide (v = b+2+1))

def stepNum (b v : ℕ) := if decide (v = b+2) then 0 else v-1

def shifted (b v i r : ℕ) :=
  min r b + (b+1) * min i b + ((b+1)*(b+1)) * v + 1

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {b v i r t : ∀ n, X n → List ℕ → ℕ}

def readPhase (B : Counter input d b) (T : Counter input d t) :
    Counter input d (fun n x s => phaseNum (b n x s) (t n x s)) :=
  let m := B.add (Counter.const 1)
  T.div (m.mul m)

def readRemaining (B : Counter input d b) (T : Counter input d t) :
    Counter input d (fun n x s => remaining (b n x s) (t n x s)) :=
  let m := B.add (Counter.const 1)
  (T.mod (m.mul m)).div m

def readRecord (B : Counter input d b) (T : Counter input d t) :
    Counter input d (fun n x s => record (b n x s) (t n x s)) :=
  let m := B.add (Counter.const 1)
  (T.mod (m.mul m)).mod m

def readMarkers (B : Counter input d b) (V : Counter input d v) :
    Read input d (fun n x s => markers (b n x s) (v n x s)) :=
  let m := B.add (Counter.const 2)
  (Read.same V m).pair <| (Read.same V (Counter.const 1)).pair
    (Read.same V (m.add (Counter.const 1)))

def readStep (B : Counter input d b) (V : Counter input d v) :
    Counter input d (fun n x s => stepNum (b n x s) (v n x s)) :=
  (Read.same V (B.add (Counter.const 2))).chooseCounter (Counter.const 0) (V.sub (Counter.const 1))

def readShifted (B : Counter input d b) (V : Counter input d v)
    (I : Counter input d i) (R : Counter input d r) :
    Counter input d (fun n x s => shifted (b n x s) (v n x s) (i n x s) (r n x s)) :=
  let m := B.add (Counter.const 1)
  (((R.minimum B).add (m.mul (I.minimum B))).add ((m.mul m).mul V)).add (Counter.const 1)

/-- The six unbounded operands of an instruction rank. -/
inductive Arg
  | span | users | target | left | right | user

def args (m u t l r j : ℕ) : Arg → ℕ
  | .span => m
  | .users => u
  | .target => t
  | .left => l
  | .right => r
  | .user => j

inductive Offset
  | literal (k : ℕ)
  | arg (a : Arg)
  | plus (a b : Offset)
  | times (a b : Offset)

namespace Offset
instance : Add Offset := ⟨plus⟩
instance : Mul Offset := ⟨times⟩
instance (n : ℕ) : OfNat Offset n := ⟨literal n⟩

def eval (x : Arg → ℕ) : Offset → ℕ
  | literal k => k
  | arg a => x a
  | plus a b => eval x a + eval x b
  | times a b => eval x a * eval x b

def read {x : ∀ n, X n → List ℕ → Arg → ℕ}
    (operand : ∀ a, Counter input d (fun n z s => x n z s a)) :
    (e : Offset) → Counter input d (fun n z s => eval (x n z s) e)
  | literal k => Counter.const k
  | arg a => operand a
  | plus a b => (read operand a).add (read operand b)
  | times a b => (read operand a).mul (read operand b)
end Offset
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
