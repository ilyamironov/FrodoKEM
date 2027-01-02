import PublicDecisionLogic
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
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


namespace Decision
open UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.PackedDetector (A F)
open Source.Adaptive.Readout.Hardware (route Room0 single)
open Joint.Switch.Focus (missing plan formulaGates fields fields_emit plan_size reverseTag)
open Address (layout pos number)
open Expr (K)
open Formula (Scanned Item)
variable (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}

/-! Read all five equality tests against the serialized challenge.
The digest fields and the query result are live wires. Only public
packet fields enter the literal readers. -/
open Joint.Switch.Focus (safe index0)
open WideRead (digestEq messageEq preEq cipherEq saltEq)
open Selector (slotVal)
open Source.Adaptive

def digest (user : Counter In d s) (j : Fin (Source.Adaptive.Readout.PackedDetector.F x.p)) :
    Scan x d (fun i z r => .var (WideRead.dg (index0 (x.u i) (s i z r)) j)) := by
  let k := safe user x.users
  let pin := (number x d Address.first).add
    ((Counter.const j.val).add ((Counter.const (Source.Adaptive.Readout.PackedDetector.F x.p)).mul k))
  exact leaf x (wire:=fun i z r => WideRead.dg (index0 (x.u i) (s i z r)) j) pin
    (fun i z _ => Address.digest_eq x i z _ j)

def compareDigests (user : Counter In d s) (recipient : Counter In d v) :
    Scan x d (fun i z r => digestEq (index0 (x.u i) (s i z r)) (index0 (x.u i) (v i z r))) :=
  equal x (Source.Adaptive.Readout.PackedDetector.F x.p)
    (fun j i z r => .var (WideRead.dg (index0 (x.u i) (s i z r)) j))
    (fun j i z r => .var (WideRead.dg (index0 (x.u i) (v i z r)) j))
    (digest x user.weaken.weaken) (digest x recipient.weaken.weaken)

def compareMessage {m : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Field x.p}
    (data : Read In d m) :
    Scan x d (fun i z r => messageEq (m i z r)) :=
  equal x (8*x.p.secBytes)
    (fun j _ _ _ => .var (WideRead.msg j))
    (fun j i z r => .bit (bytes _ (m i z r) j))
    (fun j => Address.fixed x (.inr (Source.Adaptive.Readout.Record.R 1
      (Source.Adaptive.Readout.Record.R (8*x.p.secBytes)
        (Source.Adaptive.Readout.Record.L (8*x.p.saltBytes) j)))))
    (fun j => value x (data.weaken.weaken.map (fun a => bytes _ a j)))

def comparePre {m : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Field x.p}
    (data : Read In d m) :
    Scan x d (fun i z r => preEq (m i z r)) :=
  equal x (Source.Adaptive.Readout.PackedDetector.F x.p)
    (fun j _ _ _ => .var (WideRead.replyPin j))
    (fun j i z r => .bit (privateCode x.p (m i z r) j))
    (fun j => leaf x (wire:=fun _ _ _ => WideRead.replyPin j)
      ((number x (d+2) replyBase).add (Counter.const j.val)) (fun i z _ => reply_eq x i z j))
    (fun j => value x (data.weaken.weaken.map (fun a => privateCode x.p a j)))

def compareCipher {m : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Source.Cipher x.p}
    (data : Read In d m) :
    Scan x d (fun i z r => cipherEq (m i z r)) :=
  equal x (Source.latchWidth x.p)
    (fun j _ _ _ => .var (WideRead.latch ((Compact.position x.p).symm j)))
    (fun j i z r => .bit (Source.fill (m i z r) ((Compact.position x.p).symm j)))
    (fun j => Address.fixed x (.inl ((Compact.position x.p).symm j)))
    (fun j => value x (data.weaken.weaken.map
      (fun a => Source.fill a ((Compact.position x.p).symm j))))

def compareSalt {m : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Salt x.p}
    (data : Read In d m) :
    Scan x d (fun i z r => saltEq (m i z r)) :=
  equal x (x.p.saltBytes*8)
    (fun j _ _ _ => .var (WideRead.saltWire j))
    (fun j i z r => .bit (WideRead.saltBit (m i z r) j))
    (fun j => Address.fixed x (.inl (.inr (.inr (finProdFinEquiv.symm j)))))
    (fun j => value x (data.weaken.weaken.map (fun a => WideRead.saltBit a j)))

end Decision
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
