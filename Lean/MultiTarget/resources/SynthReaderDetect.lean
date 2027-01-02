import SynthReaderParse
import WideReadLink
import WideReadPoly

/-! Only preparation depends on the probe number. Keep a single copy of
the address circuit and of the final decision circuit. The intervening
call uses the work-wire bus of the board and its charged private machine.
There is no coin- or table-dependent literal in any of the three images.
-/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 130000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source Source.Adaptive Source.Adaptive.Readout Physical.Suffix
open QuantumSparseStorage.SlotGates NormalForm.BitCircuit
open Hardware Structural.Control StructPort.Route
open WideRead (prefixOps suffixOps bus)
open WideRead.Board (operations finalLayout prepareOps length_bound)
namespace Detector

abbrev count (q : ℕ) := (q+q)+1

def index (i : Fin (count q)) : Option ℕ := if i.val < q+q then some i.val else none

variable [NeZero u] (w q k : ℕ) (z : Packet p u c)
    (ops : List (Opcode p)) (fit : ops.length ≤ q)

def before : Batch p (WideRead.Board.width p w u c q k + 1) (count q) (operations p w u c q) where
  rows i := prepareOps w q k z (index i) ops fit
  positive := Nat.succ_pos _
  bound i := by
    have h := length_bound w q k z (index i) ops fit
    dsimp only at h
    exact (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h))

def addressBatch : Batch p (WideRead.Board.width p w u c q k + 1) 1 (operations p w u c q) where
  rows _ := prefixOps (finalLayout w q k z)
  positive := Nat.succ_pos _
  bound _ := by
    have h := length_bound w q k z none [] (Nat.zero_le _)
    dsimp only at h
    exact (Nat.le_add_left _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h))

def decisionBatch : Batch p (WideRead.Board.width p w u c q k + 1) 1 (operations p w u c q) where
  rows _ := suffixOps (finalLayout w q k z)
  positive := Nat.succ_pos _
  bound _ := (Nat.le_add_left _ _).trans (length_bound w q k z none [] (Nat.zero_le _))

def fetch (i : Fin (count q)) := do
  let a ← (before w q k z ops fit).read i
  let b ← (addressBatch w q k z).read (0 : Fin 1)
  let d ← (decisionBatch w q k z).read (0 : Fin 1)
  return (a.1,b.1,d.1)

def read (i : Fin (count q)) (T : Table p) (coin : Coins p t) :
    Option (Unitary (WideRead.Board.Shared p w u c q k)) :=
  (fetch w q k z ops fit i).map fun row =>
  let h := PrivateCoins.eval coin
  let query := WidePort.privateGate (bus (finalLayout w q k z)) coin
  let decide := ((Assembly.gate h T row.2.1).trans query).trans (Assembly.gate h T row.2.2)
  Wide.Common.transfer (WideRead.Board.view p w u c q k)
    ((Assembly.gate h T row.1).trans decide)

def probe (i : Fin (q+q)) := read w q k z ops fit i.castSucc (t := t)
def terminal := read w q k z ops fit (Fin.last (q+q)) (t := t)

theorem correct (i : Fin (count q)) (T : Table p) (coin : Coins p t) :
    read w q k z ops fit i T coin =
      some (WideRead.Board.concrete w u c q k z (index i) ops T fit coin) := by
  unfold read fetch
  rw [Batch.correct, Batch.correct, Batch.correct]
  rfl

theorem probe_correct (i : Fin (q+q)) (T : Table p) (coin : Coins p t) :
    probe w q k z ops fit i T coin =
      some (WideRead.Board.concrete w u c q k z (some i.val) ops T fit coin) := by
  unfold probe
  rw [correct, index, Fin.val_castSucc, ite_eq_left i.isLt]

theorem terminal_correct (T : Table p) (coin : Coins p t) :
    terminal w q k z ops fit T coin =
      some (WideRead.Board.concrete w u c q k z none ops T fit coin) := by
  unfold terminal
  rw [correct, index, Fin.val_last, ite_eq_right (Nat.lt_irrefl _)]

theorem primitive_bound (i : Fin (count q)) (coin : Coins p t)
    (x : Bits (PackedDetector.A p)) (y : Bits (PackedDetector.F p)) :
    blockPhysical t ((before w q k z ops fit).rows i) +
      (blockPhysical t ((addressBatch w q k z).rows 0) + (WidePort.machine coin x y).2 +
        blockPhysical t ((decisionBatch w q k z).rows 0)) ≤
      WideRead.Board.time p w u c q t :=
  WideRead.Board.primitive_bound w q k z (index i) ops fit coin x y

theorem tape_length (i : Fin (count q)) :
    let W := WideRead.Board.width p w u c q k + 1
    let t := operations p w u c q
    ((before w q k z ops fit).tape i).length + ((addressBatch w q k z).tape 0).length +
      ((decisionBatch w q k z).tape 0).length =
      storage p W (count q) t + storage p W 1 t + storage p W 1 t := by
  intro W t
  rw [Batch.tape_length, Batch.tape_length, Batch.tape_length]

end Detector

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
