import MonitorPrintLift
import MonitorBoardCode
import SlimControl

/-! Public one-register printer for a complete physical test. The same
machine constructs each adaptive probe and the terminal decision. The
index register is ignored in the terminal case. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open AddressWire (Instr)
open AddressWire.Binary (encode encode_append)
open Source.Adaptive.Readout (output output_le)
open Selector.ControlRow (localGates)
open Expr (K)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {U C W V O : ℕ → ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C

section
variable (x : Input)
    (f : ∀ i, Fin (Loader.width x i+1) ↪ Fin (V i+1))
    (eq : ∀ i j, (f i j).val = O i + j.val)
    (offset : Counter (PacketBits x.p x.u x.c) 1 (fun i _ _ => O i))

def localAt (g : PulseEmit.Program x.p x.u x.c (Loader.width x))
    (b : Indexed (PacketBits x.p x.u x.c) 1 (missing x.p) (fun i z r => (g i z r).map fields)) :
    UniformCircuit.Routine.Streaming.Script (PacketBits x.p x.u x.c) 1 (fun i z r =>
      encode (AddressWire.Install.code (f i) (((g i z r).map Op.localGate).map Instr.legacy))) :=
  emitAt f eq offset g b

variable [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]

def afterAt : UniformCircuit.Routine.Streaming.Script (PacketBits x.p x.u x.c) 1 (fun i z _ =>
    let layout := Address.layout x i z
    encode (AddressWire.Install.code (f i) ((WideRead.prefixOps layout).map Instr.legacy ++
      AddressWire.Bridge.Raw.code (WideRead.bus layout) ++
      (WideRead.suffixOps layout).map Instr.legacy))) :=
  let front := localAt x f eq offset (Address.program x) (Address.reader x 1)
  let bus := bridgeAt x f eq offset
  let last := localAt x f eq offset (Decision.program x) (Decision.reader x 1)
  ((front.append bus).append last).congr (by
    intro i z r _
    simp only [AddressWire.Install.append,encode_append]
    rfl)

end

private theorem mergeOps {n v : ℕ} (f : Fin n ↪ Fin (v+1))
    (xs ys zs : List (Op p n)) :
    encode (AddressWire.Install.code f (xs.map Instr.legacy)) ++
      encode (AddressWire.Install.code f (ys.map Instr.legacy)) ++
      encode (AddressWire.Install.code f (zs.map Instr.legacy)) =
    encode (AddressWire.Install.code f ((xs ++ ys ++ zs).map Instr.legacy)) := by
  simp only [List.map_append,AddressWire.Install.append,encode_append]

variable (f : ∀ i, Fin (Loader.width (ofFamily a sz) i+1) ↪ Fin (V i+1))
    (eq : ∀ i j, (f i j).val = O i + j.val)
    (offset : Counter (PacketBits p U C) 1 (fun i _ _ => O i))
    (probe : Bool)

def prepareAt : UniformCircuit.Routine.Streaming.Script In 1 (fun i z r =>
    encode (AddressWire.Install.code (f i) ((WideRead.Board.prepareOps (p:=p) (u:=U i) (c:=C i)
      (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r)
      (a.code i z.1.keys) (a.uniform.length i z.1.keys)).map Instr.legacy))) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  letI : ∀ i, NeZero ((X).c i) := hc
  let load := loadAt X f eq offset
  let ctrl := localAt X f eq offset (localGates a sz probe) (Slim.controlIndex a sz probe)
  let tr := localAt X f eq offset (Transform.program X) (Transform.reader X 1)
  exact ((load.append ctrl).append tr).congr (by
    intro i z r _
    exact mergeOps (f i) (Loader.ops X i z)
      ((localGates a sz probe i z r).map Op.localGate)
      ((Transform.program X i z r).map Op.localGate))

private theorem joinOps {n v : ℕ} (f : Fin n ↪ Fin (v+1))
    (xs ys : List (Instr p n)) :
    encode (AddressWire.Install.code f xs) ++ encode (AddressWire.Install.code f ys) =
      encode (AddressWire.Install.code f (xs ++ ys)) := by
  rw [AddressWire.Install.append,encode_append]

def wiredAt : UniformCircuit.Routine.Streaming.Script In 1 (fun i z r =>
    encode (AddressWire.Install.code (f i) (WideRead.Board.wired (p:=p) (u:=U i) (c:=C i)
      (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r)
      (a.code i z.1.keys) (a.uniform.length i z.1.keys)))) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  letI : ∀ i, NeZero ((X).c i) := hc
  exact ((prepareAt a sz f eq offset probe).append (afterAt X f eq offset)).congr (by
    intro i z r _
    exact joinOps (f i) _ _)

open Free.Compact.Detector (offsetExpr wires wires_val)

/-- Includes the digest loader, the replayed adaptive controller,
the transform, the address computation, both exchanges of the reply
register, the raw private query and the final Boolean computation. -/
def detector : UniformCircuit.Routine.Streaming.Script In 1 (fun i z r =>
    encode (Free.Compact.Detector.code a sz i z (Selector.ControlRow.index probe r))) :=
  let off := Address.number X 1 (offsetExpr p)
  (wiredAt a sz (wires a sz) (wires_val a sz) off probe).congr (by
    intro i z r _
    have same (ys : List (Source.Opcode p)) (hy : ys.length ≤ Q i)
        (e : ys = a.code i z.1.keys) :
        WideRead.Board.wired (p:=p) (u:=U i) (c:=C i)
          (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r) ys hy =
          WideRead.Board.wired (p:=p) (u:=U i) (c:=C i)
            (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r)
            (a.code i z.1.keys) (a.uniform.length i z.1.keys) := by
      subst ys
      rfl
    exact congrArg (fun xs => encode (AddressWire.Install.code (wires a sz i) xs))
      (same (output a i z.1.keys) (output_le a i z.1.keys) (a.generated i z.1.keys).2).symm)

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
