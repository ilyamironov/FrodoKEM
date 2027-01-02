import PublicOpAcceptPins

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
set_option maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout
open Source (Position Cipher latchWidth replyWidth)
open Source.Adaptive.Readout.Packed (WireBit TagPin AddrPin Gate Mux payload)
open Source.Adaptive.Readout.Packed.Tick (rawField rawReply liftOut Channel)
open Source.Adaptive.Readout.Pulse.Payload (Pin)
open Source.Adaptive.Readout.Hardware (Device)
open Control.Structural (Pass)
open Formula (Item)
namespace Accept
variable (x : Input) {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (src : Counter (PacketBits x.p x.u x.c) d s) (idx : Counter (PacketBits x.p x.u x.c) d v) (time : Counter (PacketBits x.p x.u x.c) d h)
open Formula (Scanned)

variable {f g : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Formula.Plan (Token x.p)}

def under (a : Counter In d s) (b : Counter In d v)
    (yes : Scanned In d Z f) (no : Scanned In d Z g) :
    Scanned In d Z (fun i z r => if s i z r < v i z r then f i z r else g i z r) :=
  (Scanned.branch (Read.lt a b) yes no).congr (by intros; simp only [decide_eq_true_eq])

def static (b : Bool)
    (yes : Scanned In d Z f) (no : Scanned In d Z g) :
    Scanned In d Z (fun i z r => if b then f i z r else g i z r) :=
  if hb : b then yes.congr (by intros;rw [ite_eq_left hb])
  else no.congr (by intros;rw [ite_eq_right hb])

def usr (idx : Counter In d v) :
    Counter In d (fun i z r => userOffset (x.w i) (v i z r)) :=
  let a := Address.number x d (Expr.w+1)
  (Counter.const 1).add (a.add (a.add (a.add idx)))

def tagged (idx : Counter In d v) (slot : ℕ) :
    Counter In d (fun i z r => tagOffset x.p (x.w i) (x.u i) slot (v i z r)) :=
  let w := Address.number x d Expr.compact
  (Counter.const 1).add (w.add (idx.add (Counter.const (Fintype.card (TagPin x.p)*slot))))

def readLatch (a : Option (Cipher x.p)) :
    Scanned In d Z (fun i z r => rawLatch x.p (x.w i) (x.u i) (s i z r) (v i z r) a) := by
  cases a with
  | none =>
    let j := (Address.number x d Expr.u).add
      ((Address.number x d Expr.reply).add ((Counter.const 1).add idx))
    exact Scanned.leaf G (src.add (usr x j))
  | some a =>
    let b := readValue (Option (Source.Position x.p)) (idx.add (Counter.const 1))
    exact Scanned.bit G (b.map (fun o => o.elim false (Source.fill a)))

def readSelection (pre : Bool) :
    Scanned In d Z (fun i z r => selection x.p (x.w i) (x.u i) (s i z r) (v i z r) pre) := by
  cases pre with
  | false => exact Scanned.leaf G (src.add (tagged x ((Counter.const 4).add idx) 0))
  | true => exact Scanned.bit G (Read.const false)

def readAnswer :
    Scanned In d Z (fun i z r => answer x.p (x.w i) (x.u i) (s i z r) (v i z r)) :=
  let j := (Counter.const 4).add
    ((Address.number x d (1+Expr.addr)).add (idx.add (Counter.const 1)))
  Scanned.leaf G (src.add (tagged x j 1))

def readRaw (a : Option (Cipher x.p)) (pre reply : Bool) :
    Scanned In d Z (fun i z r => rawPlan x.p (x.w i) (x.u i) (4*x.q i)
      (s i z r) (v i z r) a pre reply (h i z r)) := by
  let addr := Address.number x d
  let users := addr (20+(Expr.b+1)+3*(Expr.w+1)+2*Expr.frame)
  let cipher := users.add (addr Expr.u)
  let choice := cipher.add (addr Expr.latch)
  let result := choice.add (addr (1+Expr.addr))
  let off := Scanned.bit G (zero:=Z) (Read.const (input:=In) (d:=d) false)
  unfold rawPlan
  dsimp only
  refine under x idx (Counter.const 20) ?_ ?_
  · exact Scanned.bit G (Read.same idx (Counter.const (if reply then 19 else if pre then 15 else 17)))
  refine under x idx (addr (20+(Expr.b+1))) ?_ ?_
  · cases reply <;> cases pre
    · exact Scanned.bit G (Read.same (idx.sub (Counter.const 20)) (Counter.const 0))
    · exact Scanned.bit G (Read.same (idx.sub (Counter.const 20)) time)
    all_goals exact Scanned.bit G (Read.same (idx.sub (Counter.const 20)) (Counter.const 0))
  refine under x idx users off ?_
  refine under x idx cipher (static x reply off
    (Scanned.leaf G (src.add (usr x (idx.sub users))))) ?_
  refine under x idx choice (static x reply off (readLatch x src (idx.sub cipher) a)) ?_
  exact under x idx result (static x reply off (readSelection x src (idx.sub choice) pre))
    (static x reply (readAnswer x src (idx.sub result)) off)

end Accept
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
