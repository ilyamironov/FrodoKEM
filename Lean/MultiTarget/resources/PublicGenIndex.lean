import PublicGenMux
import PublicGenTemp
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
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! One public indexed reader for the address layer shared by all
probe rows and the terminal detector. It does not take a gate catalog,
a table, a mask or a random tape as input. -/
namespace Address
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Hardware (route)
open Source.Adaptive.Readout.PackedDetector (A)
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates fields fields_emit plan_size reverseTag toLines)
open Formula (Scanned)

variable (x : Input) [∀ i, NeZero (x.u i)]
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
local notation "D" => Fin (A x.p)
variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))

def row (b : D) :=
  (route WideRead.address (WideRead.first (layout x i z))).issue (Header x.p) b

theorem row_fields (b : D) :
    let e := plan x.p (pos x i z) (WideRead.address b)
    let dst := outputBase.eval x i + b.val
    (row x i z b).map fields = Formula.finish G reverseTag e
      (Formula.bank (tempBase.eval x i) dst e.size) dst := by
  intro e dst
  let a := route WideRead.address (WideRead.first (layout x i z))
  have h := fields_emit (p:=x.p) (WideRead.address b) a.src (a.dst b)
    (a.tmp ∘ a.mem b) (tempBase.eval x i) (fun j => temp_eq x i z (a.mem b j))
  have out : (a.dst b).val = dst := address_eq x i z b
  rw [out] at h
  unfold e
  rw [plan_size]
  exact h

def readRow (d : ℕ) (b : D) : Indexed In d Z (fun i z _ => (row x i z b).map fields) :=
  let out := (number x d outputBase).add (Counter.const b.val)
  let a := address (d:=d) x b
  (Scanned.finish G a (a.bank (number x d tempBase) out) out reverseTag rfl).congr
    (fun i z _ _ => (row_fields x i z b).symm)

def readList (d : ℕ) : (l : List D) →
    Indexed In d Z (fun i z _ => (l.flatMap (row x i z)).map fields)
  | [] => Indexed.nil
  | b :: bs => ((readRow x d b).append (readList d bs)).congr (by
      intro i z r _
      rw [List.flatMap_cons,List.map_append])

def program : PulseEmit.Program x.p x.u x.c (Loader.width x) :=
  fun i z _ => (WideRead.query x.p (x.w i) (x.u i)).emit
    (WideRead.first (layout x i z)) (Header x.p)

def reader (d : ℕ) : Indexed In d Z (fun i z r => (program x i z r).map fields) :=
  readList x d (Rank.ordered D)

def lines (d : ℕ) := toLines (program x) (reader x d)

def emit (d : ℕ) : ScriptAt x.p x.u x.c d (fun i z _ =>
    Assembler.ins (WideRead.prefixOps (layout x i z))) :=
  (lines x d).print

theorem generated :
    let f := (emit x 0).uniform
    f.machine.emits i (serial true z) (f.time i)
      (Assembler.ins (WideRead.prefixOps (layout x i z))) :=
  (emit x 0).uniform.generates i z

end Address
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
