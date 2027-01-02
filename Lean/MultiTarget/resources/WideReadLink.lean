import WideReadAll
import WideReadMeter
import WideFrame

/-! The readout on the shared sparse register is a permutation of wire
names. The reserved suffix, including its last output bit, is zero at entry.
The readout does not use the separate scratch allocated for local gates. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware
open Structural.Control StructPort.Route

namespace Board
variable {q : ℕ}

variable (w u c q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (h : Tape p) (T : Table p)

abbrev reserve (p : Profile) (w u c q : ℕ) :=
  Shadow.fields p u + tailWidth p w u c q

abbrev Shared (p : Profile) (w u c q k : ℕ) :=
  Wide.Common.Space p (span p w q k) (reserve p w u c q)

abbrev view (p : Profile) (w u c q k : ℕ) :=
  Wide.Common.view p (span p w q k) (reserve p w u c q)

def result (out : Shared p w u c q k) :=
  (view p w u c q k out).2.2 (Fin.last _)

theorem transfer_label
    (x : Register p (span p w q k)) (out : Shared p w u c q k)
    (g : Unitary (Register p (width p w u c q k+1)))
    (hy : prepared (Wide.Common.transfer (view p w u c q k) g)
      (Wide.Common.embed (reserve p w u c q) x) out ≠ 0) :
    prepared g (before w u c q k x) (view p w u c q k out).2 ≠ 0 := by
  have alive := Wide.Common.readout (view p w u c q k)
    (Wide.Common.embed (reserve p w u c q) x) out g hy
  unfold view at alive
  rw [Wide.Common.view_label] at alive
  exact alive

def linked (limit : ops.length ≤ q) : Unitary (Shared p w u c q k) :=
  Wide.Common.transfer (view p w u c q k) (read w u c q k z idx ops h T limit)

def concrete {t : ℕ} (limit : ops.length ≤ q) (coin : Coins p t) :
    Unitary (Shared p w u c q k) :=
  Wide.Common.transfer (view p w u c q k) (physical w u c q k z idx ops T limit coin)

def linkedSpace (p : Profile) (w u c q k t : ℕ) :=
  space p w u c q k t + Wide.extra p

theorem linked_space (t : ℕ) :
    Shadow.setup p t + (portWidth p + (width p w u c q k + 1)) +
      (portWidth p + 1) + Horner.scratch p (2*t) + Wide.extra p ≤
        linkedSpace p w u c q k t :=
  Nat.add_le_add_right (space_bound (p:=p) (u:=u) (c:=c) w q k t) _

open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p))

section
variable {users widths : ℕ → ℕ} (a : Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap)
local notation "R" => Joint.programs a j cap v h T
local notation "W" => (widths j)
local notation "Q" => (a.uniform.time j)
local notation "U" => (users j)
local notation "L" => reserve p W U cap Q
theorem linked_column (base : Ietf.Primitives)
    (y : Physical.Label p W (R).height) (out : Shared p W U cap Q k)
    (hy : prepared (linked W U cap Q k v idx (Readout.output a j v.1.keys) h T (Readout.output_le a j v.1.keys))
      (Wide.Common.embed L ((BitSparse.frame cx W Q k (R).fits).label y)) out ≠ 0) :
    result W U cap Q k out = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y := by
  apply read_column k idx h T cx a j cap v base y (view p W U cap Q k out).2
  exact transfer_label W U cap Q k ((BitSparse.frame cx W Q k (R).fits).label y) out
    (read W U cap Q k v idx (Readout.output a j v.1.keys) h T (Readout.output_le a j v.1.keys)) hy

theorem concrete_column (base : Ietf.Primitives) {t : ℕ}
    (coin : Coins p t) (hc : h = PrivateCoins.eval coin)
    (y : Physical.Label p W (R).height) (out : Shared p W U cap Q k)
    (hy : prepared (concrete W U cap Q k v idx (Readout.output a j v.1.keys) T (Readout.output_le a j v.1.keys) coin)
      (Wide.Common.embed L ((BitSparse.frame cx W Q k (R).fits).label y)) out ≠ 0) :
    result W U cap Q k out = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y := by
  apply physical_column k idx h T cx a j cap v base coin hc y (view p W U cap Q k out).2
  exact transfer_label W U cap Q k ((BitSparse.frame cx W Q k (R).fits).label y) out
    (physical W U cap Q k v idx (Readout.output a j v.1.keys) T (Readout.output_le a j v.1.keys) coin) hy

theorem concrete_time {t : ℕ} (coin : Coins p t) (x : Bits (A p)) (y : Bits (PackedDetector.F p)) :
    let d := finalLayout W Q k v
    Shadow.setup p t +
      (blockPhysical t (prepareOps W Q k v idx (Readout.output a j v.1.keys) (Readout.output_le a j v.1.keys)) +
       (blockPhysical t (prefixOps d) + (WidePort.machine coin x y).2 +
         blockPhysical t (suffixOps d))) ≤
      Shadow.setup p t + time p W U cap Q t :=
  Nat.add_le_add_left (primitive_bound W Q k v idx (Readout.output a j v.1.keys) (Readout.output_le a j v.1.keys) coin x y) _

end
end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
