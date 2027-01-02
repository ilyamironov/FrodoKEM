import PublicTransformRead
import PublicGen
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Transform
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing fields reverseTag fields_dagger RawGate challenge Challenge)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Bennett (Bin gateCodes)
open Source.Adaptive.Readout.PackedDetector (A F)
open Assembler (literal)
variable {p : Profile} {w u c n : ℕ} {I J : Type}
variable (x : Input) {d : ℕ}
    {s v h y : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "Z" => missing x.p
local notation "S" i:max => WideRead.span x.p (x.w i) (x.q i) (Expr.K x i)

/-! Relate the counters for the postorder traversal to the transform's
actual lane and temporary registers on the shared detector board. -/
open WideRead.Board
def output := Address.bankEnd+Expr.answer
def start := output+1+Expr.field+Expr.scratch

abbrev rack (i : ℕ) := place x.p (x.w i) (x.u i) (x.c i) (x.q i) (Expr.K x i)

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
abbrev layout := transformLayout (rack x i) z
abbrev bank := (Shadow.total z (S i)).position (layout x i z)

theorem src_eq : (fun a => ((bank x i z).src a).val) = pos x.p (x.u i) (S i) := by
  funext a
  cases a <;> rfl

theorem dst_eq : (bank x i z).dst.val = output.eval x i := by
  change _ = Address.first.eval x i + Shadow.fields x.p (x.u i) + Expr.answer.eval x i
  rw [Address.first_eq,Address.answer_eq]
  change Shadow.raw x.p (S i) + (Shadow.fields x.p (x.u i) +
    Rank.position (lane (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i) (u:=x.u i))) = _
  simp only [lane,Rank.position_inl,Rank.position_inr,Rank.position_unit,Nat.add_zero,Nat.add_assoc]

theorem tmp_eq (j : ℕ) (hj : j < (Shadow.total z (S i)).nodes) :
    ((bank x i z).pos j).val = start.eval x i+j := by
  erw [bank,Readout.Bennett.Formula.position_at _ (layout x i z) _ hj.le]
  change _ = ((Address.first.eval x i + Shadow.fields x.p (x.u i) + Expr.answer.eval x i) +
    1+Readout.PackedDetector.F x.p + Expr.scratch.eval x i)+j
  rw [Address.first_eq,Address.answer_eq]
  have h : j < Shadow.totalSize x.p (x.u i) (x.c i)+1 := by
    rw [Shadow.total_nodes] at hj
    omega
  change Shadow.raw x.p (S i) + (Shadow.fields x.p (x.u i) +
    Rank.position (tr (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i) (u:=x.u i) ⟨j,h⟩)) = _
  simp only [tr,Rank.position_inl,Rank.position_inr,Rank.position_fin,
    Fintype.card_unit,Fintype.card_fin,Nat.add_assoc]
  rfl

def program : PulseEmit.Program x.p x.u x.c (Loader.width x) :=
  fun i z _ => (transform z (x.w i) (x.q i) (Expr.K x i)).emit (layout x i z) (Header x.p)

theorem program_eq (r : List ℕ) :
    (program x i z r).map fields =
      finish x.p (pos x.p (x.u i) (S i)) (Shadow.total z (S i)) (start.eval x i) (output.eval x i) := by
  have h := getFinish (bank x i z) x.p (start.eval x i) (Shadow.total z (S i)) (tmp_eq x i z)
  rw [src_eq,dst_eq] at h
  exact h

variable [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]

def reader (d : ℕ) : Indexed In d Z (fun i z r => (program x i z r).map fields) :=
  (completeRead x (Address.number x d start) (Address.number x d output)).congr
    (fun i z r _ => (program_eq x i z r).symm)

def lines (d : ℕ) := Joint.Switch.Focus.toLines (program x) (reader x d)

def emit (d : ℕ) : ScriptAt x.p x.u x.c d (fun i z _ =>
    Assembler.ins (trOps (rack x i) z)) :=
  (lines x d).print

theorem generated :
    let f := (emit x 0).uniform
    f.machine.emits i (serial true z) (f.time i)
      (Assembler.ins (trOps (rack x i) z)) :=
  (emit x 0).uniform.generates i z

end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
