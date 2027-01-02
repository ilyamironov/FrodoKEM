import PublicDecisionPins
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

open Joint.Switch.Focus (plan_disj)
open Source.Adaptive.Readout (both either eqBit)
open Source.Adaptive.Readout.Packed (Mux)

abbrev Family (x : Input) := ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ →
    WideRead.Gate x.p (x.w i) (x.u i)

abbrev Scan (x : Input) [∀ i, NeZero (x.u i)] (d : ℕ) (e : Family x) :=
  Scanned (PacketBits x.p x.u x.c) d (missing x.p) (fun i z r => plan x.p (pos x i z) (e i z r))

variable {a b c : Family x}

def conj (l : Scan x d a) (r : Scan x d b) :
    Scan x d (fun i z v => both (a i z v) (b i z v)) :=
  Scanned.lut G (Read.const (fun (x y _ : Bool) => x && y)) l r (Scanned.bit G (Read.const false))

def join (l : Scan x d a) (r : Scan x d b) :
    Scan x d (fun i z v => either (a i z v) (b i z v)) :=
  Scanned.lut G (Read.const (fun (x y _ : Bool) => x || y)) l r (Scanned.bit G (Read.const false))

def mux (test : Scan x d c) (l : Scan x d a) (r : Scan x d b) :
    Scan x d (fun i z v => Mux (c i z v) (a i z v) (b i z v)) :=
  Scanned.lut G (Read.const (fun (x y z : Bool) => if x then y else z)) test l r

def eqFalse (l : Scan x d a) :
    Scan x d (fun i z v => eqBit (a i z v) false) :=
  Scanned.lut G (Read.const (fun (x _ _ : Bool) => decide (x = false))) l
    (Scanned.bit G (Read.const false)) (Scanned.bit G (Read.const false))

def xor (l : Scan x d a) (r : Scan x d b) :
    Scan x d (fun i z v => .lut (fun x y _ => x ^^ y) (a i z v) (b i z v) (.bit false)) :=
  Scanned.lut G (Read.const (fun (x y _ : Bool) => x ^^ y)) l r (Scanned.bit G (Read.const false))

def value {f : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Bool} (bit : Read In d f) :
    Scan x d (fun i z r => .bit (f i z r)) := Scanned.bit G bit

def leaf {wire : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ →
    WideRead.Pin x.p (x.w i) (x.u i)} (idx : Counter In d s)
    (h : ∀ i z r, pos x i z (wire i z r) = s i z r) :
    Scan x d (fun i z r => .var (wire i z r)) :=
  (Scanned.leaf G (zero:=Z) idx).congr (by intro i z r _;rw [plan,h])

def vector (n : ℕ) (bits : Fin n → Family x)
    (read : ∀ j, Scan x (d+2) (fun i z r => bits j i z r.tail.tail)) :
    Scan x d (fun i z r => Source.Adaptive.Readout.disj (fun j => bits j i z r) (List.finRange n)) := by
  let j := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let which := readValue (Option (Fin n)) (j.add (Counter.const 1))
  let e := Scanned.select (zero:=Z) which
    (arms:=fun o i z r => o.elim (Formula.bit G false) (fun a => plan x.p (pos x i z) (bits a i z r.tail.tail)))
    (fun o => by cases o with
      | none => exact Scanned.bit G (Read.const false)
      | some a => exact read a)
  refine (Scanned.vector G (Counter.const n) e).congr ?_
  intro i z r _
  rw [plan_disj,Formula.vector,List.finRange,List.map_ofFn]
  apply congrArg (Formula.disj G)
  apply congrArg List.ofFn
  funext t
  change (valueAt (Option (Fin n)) (Rank.position (some t))).elim _ _ = _
  rw [valueAt_pos]
  rfl

def equal (n : ℕ) (f g : Fin n → Family x)
    (first : ∀ j, Scan x (d+2) (fun i z r => f j i z r.tail.tail))
    (second : ∀ j, Scan x (d+2) (fun i z r => g j i z r.tail.tail)) :
    Scan x d (fun i z r => WideRead.equal (fun j => f j i z r) (fun j => g j i z r)) :=
  eqFalse x (vector x n
    (fun j i z r => .lut (fun x y _ => x ^^ y) (f j i z r) (g j i z r) (.bit false))
    (fun j => xor x (first j) (second j)))

end Decision
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
