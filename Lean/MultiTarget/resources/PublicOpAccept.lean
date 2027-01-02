import PublicOpAcceptPlan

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
variable {f g l : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Formula.Plan (Token x.p)}

def whenEq (a : Counter In d s) (b : Counter In d v)
    (yes : Scanned In d Z f) (no : Scanned In d Z g) :
    Scanned In d Z (fun i z r => if s i z r = v i z r then f i z r else g i z r) :=
  (Scanned.branch (Read.same a b) yes no).congr (by intros; simp only [decide_eq_true_eq])

def readTag (i j : ℕ) :
    Scanned In d Z (fun n z r => tag x.p (x.w n) (x.u n) (s n z r) i j) :=
  Scanned.leaf G (src.add (tagged x (Counter.const j) i))

def readJoin (a : Scanned In d Z f) (b : Scanned In d Z g) :
    Scanned In d Z (fun i z r => join x.p (f i z r) (g i z r)) :=
  Scanned.lut G (Read.const (fun a b _ => a || b)) a b (Scanned.bit G (Read.const false))

def readConj (a : Scanned In d Z f) (b : Scanned In d Z g) :
    Scanned In d Z (fun i z r => conj x.p (f i z r) (g i z r)) :=
  Scanned.lut G (Read.const (fun a b _ => a && b)) a b (Scanned.bit G (Read.const false))

def readMux (a : Scanned In d Z f) (b : Scanned In d Z g) (c : Scanned In d Z l) :
    Scanned In d Z (fun i z r => mux x.p (f i z r) (g i z r) (l i z r)) :=
  Scanned.lut G (Read.const (fun (a b c : Bool) => if a then b else c)) a b c

def readTest (i : ℕ) :
    Scanned In d Z (fun n z r => test x.p (x.w n) (x.u n) (s n z r) i) :=
  let bit := readTag x src i
  readJoin x (readJoin x (bit 0) (bit 1)) (readJoin x (bit 2) (bit 3))

def readSave :
    Read In d (fun i z r =>
      if Reg.phaseAt (4*x.q i) (h i z r) = 4*x.q i+3
      then mark (4*x.q i) (v i z r) 18 (Reg.recordAt (4*x.q i) (h i z r)+1)
      else false) :=
  let fire := Read.same (Reg.phaseRead x time) (Address.number x d (Expr.b+3))
  let out := readMark x idx ((Reg.recordRead x time).add (Counter.const 1)) 18
  ((fire.pair out).map (fun a => if a.1 then a.2 else false)).congr
    (by intros; simp only [decide_eq_true_eq];rfl)

def readAt (a : Option (Cipher x.p)) :
    Scanned In d Z (fun i z r => atTime x.p (x.w i) (x.u i) (4*x.q i)
      (s i z r) (v i z r) (h i z r) a) :=
  let step := Reg.tickRead x time
  let phase := Reg.phaseRead x time
  let boot := Address.number x d (Expr.b+2)
  let post := Address.number x d (Expr.b+3)
  let field := readLifted x src idx (Reg.recordRead x time) a
  let q := Scanned.bit G (zero:=Z) (readMark x idx (Counter.const 0) 16)
  let off := Scanned.bit G (zero:=Z) (Read.const (input:=In) (d:=d) false)
  let tag2 := readTag x src 0 2
  let first := whenEq x phase boot (readMux x (readTest x src 0) (field true false) off) off
  let send := readMux x tag2
    (whenEq x phase (Counter.const 1) q (whenEq x phase post (field false false) off)) off
  let save := readMux x (readConj x tag2 (readTest x src 1))
    (Scanned.bit G (readSave x idx time)) off
  let restore := whenEq x phase post
    (readMux x (readConj x tag2 (readTag x src 1 3)) (field false true) off) off
  let resume := Scanned.bit G (zero:=Z) (Reg.carryRead x idx time 4 2 true)
  under x step (Counter.const 1) first (under x step (Counter.const 2) send
    (under x step (Counter.const 3) save (under x step (Counter.const 4) restore resume)))

end Accept
variable (x : Input) {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (src : Counter (PacketBits x.p x.u x.c) d s) (idx : Counter (PacketBits x.p x.u x.c) d v) (time : Counter (PacketBits x.p x.u x.c) d h)

/-- An accepted submission accesses only clock fields, the current output
index, the public literal and addresses relative to the preceding layer. -/
def acceptItem (a : Option (Cipher x.p)) : Item In d Z :=
  Item.ofScan (Accept.readAt x src idx time a)

theorem acceptItem_eq (a : Option (Cipher x.p)) (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
    (r : List ℕ) (_hr : r.length = d) (k : ℕ)
    (j : Channel x.p (x.w i) (x.u i) (4*x.q i)) (t : Pulse.Time (4*x.q i))
    (hj : v i z r = Rank.position j) (ht : h i z r = Rank.position t) :
    (acceptItem x src idx time a).val i z r =
      plan x.p (Device.consecutive (s i z r)) (Packed.Tick.accept (c:=x.c i) (k:=k)
        a t.2.2.val (Pulse.phase t.1) j t.2.1.val) := by
  change Accept.atTime x.p (x.w i) (x.u i) (4*x.q i)
    (s i z r) (v i z r) (h i z r) a = _
  rw [hj,ht]
  exact Accept.atTime_eq (x.c i) k _ a j t

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
