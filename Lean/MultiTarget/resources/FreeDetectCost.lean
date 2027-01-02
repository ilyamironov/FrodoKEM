import FreeDetectInspect

/-! Tariff for the private-independent detector. The non-query leaves
include fixed local operations. Their price is a separate argument. -/
namespace Frodo.Security.SeedOnly.UniformGate.FreeDetect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware hold dummy)
open BitSparse.Packed (reserveSize)
variable {p : Profile} {w n q d k u c : ℕ} {I : Type} [Fintype I]

theorem weighted (a : Program p I) (v x y : ℕ) :
    a.weighted v x y + a.calls*y = a.calls*v + a.weighted y x y := by
  induction a with
  | block => simp only [Program.weighted,Program.calls,zero_mul,zero_add,add_zero]
  | lookup => simp only [Program.weighted,Program.calls,one_mul]
  | seq a b ha hb =>
    rw [Program.weighted,Program.weighted,Program.calls,Nat.add_mul,Nat.add_mul]
    omega
  | inverse _ ih => exact ih

theorem weighted_no_shared (a : Program p I) (h : Tape p)
    (free : (a.lower h).queries = 0) (v x y : ℕ) :
    a.weighted v x y + a.calls*y = a.calls*v + a.leaves*y := by
  rw [weighted,← Program.weighted_lower a h,Program.leaves_eq a h,Shared.Circuit.price,free]
  simp [Shared.classicalWork]

theorem splice_leaves (d : WidePort.Bus p n) (a b e : Program p (Register p n)) :
    (splice d a b e).leaves = a.leaves + ((b.leaves + 3) + e.leaves) := by
  rw [Program.leaves,splice,Program.weighted,Program.weighted,Program.weighted,
    Program.weighted_reserve,Program.weighted_reserve,Program.weighted_reserve]
  rfl

theorem board_leaves [NeZero u] (w q k : ℕ) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (fit : ops.length ≤ q) (idx : Option ℕ) :
    (board w q k z ops fit idx).leaves ≤ WideRead.Board.operations p w u c q + 5 := by
  rw [board,splice_leaves,block_size,block_size,block_size]
  have h := WideRead.Board.length_bound w q k z idx ops fit
  dsimp only at h
  omega

local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    (k : ℕ) (idx : Option ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "S" => reserveSize p W Q k
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "det" => inspect a j cap z k idx

theorem inspect_leaves :
    (det).leaves ≤ WideRead.Board.operations p W U cap Q + 5 := by
  rw [Program.leaves,inspect_price]
  exact board_leaves W Q S z ops fit idx

theorem inspect_limit (v x y : ℕ) :
    (det).weighted v x y ≤
      (2*U+2)*v + (WideRead.Board.operations p W U cap Q + 5 - (2*U+2))*y := by
  have eq := weighted_no_shared (det) _ (inspect_queries a j cap z k idx (fun _ => Stage.blank p)) v x y
  have le := inspect_leaves a j cap z k idx
  rw [inspect_calls] at eq
  have adj : (det).leaves ≤ (WideRead.Board.operations p W U cap Q + 5 - (2*U+2)) + (2*U+2) := by
    omega
  have up := Nat.mul_le_mul_right y adj
  rw [Nat.add_mul] at up
  exact Nat.le_of_add_le_add_right (eq.trans_le
    ((Nat.add_le_add_left up _).trans (le_of_eq (Nat.add_assoc _ _ _).symm)))

end
end Frodo.Security.SeedOnly.UniformGate.FreeDetect
