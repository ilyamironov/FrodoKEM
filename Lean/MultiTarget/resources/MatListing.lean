import QAssembler
import UniformBasis

/-! A single answer wire is shared by all event tests. The only operations
outside the parser's alphabet are fixed data unitaries. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins RewindAmplify
namespace Circuit
variable {n q : ℕ}


inductive Instruction (p : Profile) (n : ℕ)
  | plain (op : Op p n)
  | fixed (U : Unitary (Register p n))

def lowerOne : Instruction p n → Program p (Register p n)
  | .plain op => op.lower
  | .fixed U => .block (.fixed U)

def lower : List (Instruction p n) → Program p (Register p n)
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | g :: gs => .seq (lowerOne g) (lower gs)

structure Piece (p : Profile) (n : ℕ) where
  before : List (Instruction p n)
  test : List (Op p n)
  after : List (Instruction p n)

structure Listing (p : Profile) (n q : ℕ) where
  boot : List (Instruction p n)
  cells : Fin q → Piece p n
  tail : List (Op p n)
  signal : Fin n

def cell (s : Fin n) (x : Piece p n) : Assembly.Cell p (Register p n) where
  before := lower x.before
  test := block x.test
  oracle := lower x.after
  ready := probeBit p s

def script (L : Listing p n q) : Assembly.Script p (Register p n) where
  initial := initial p n
  boot := lower L.boot
  cells := List.ofFn fun i => cell L.signal (L.cells i)
  decide := block L.tail
  event := probeBit p L.signal

theorem gate_append (h : Tape p) (T : Table p) (g r : List (Instruction p n)) :
    Assembly.gate h T (lower (g ++ r)) =
      (Assembly.gate h T (lower g)).trans (Assembly.gate h T (lower r)) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change (Assembly.gate h T (lowerOne a)).trans (Assembly.gate h T (lower (g++r))) = _
    rw [ih]
    rfl

theorem plain (xs : List (Op p n)) : lower (xs.map Instruction.plain) = block xs := by
  induction xs with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,lower,ih]; rfl

end Circuit
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
