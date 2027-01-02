import RouteBoardPos
import RoutePacket
import PublicGenWidth

/-! Unary counters for all common-register locations of the marker.
The caller supplies the public loop counters for user and slot. No
address is read from the quantum input. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming (Counter packetInput)
open PublicGen (Expr ofFamily)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) {d : ℕ}
    {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
local notation "In" => packetInput p users caps true
local notation "X" => ofFamily a sz
local notation "Q" => a.uniform.time
local notation "N" => fun j => Packed.Tick.Sweep.wires p (widths j) (users j) (caps j) (Q j) (2*Q j)

private def num (e : Expr) : Counter In d (fun j _ _ => e.eval X j) :=
  (Counter.unary (e.gen X).generate 1).congr (by intros; rw [one_mul])

def slotCount : Counter In d (fun j _ _ => 2*(Q j + Q j)+2) :=
  num a sz Expr.slots

def usersCount : Counter In d (fun j _ _ => users j) :=
  num a sz Expr.u

private def sel := Expr.port + Expr.selector (2*Expr.q)
private def scan :=
  let h := Expr.hash + Expr.field
  sel + ((Expr.u*Expr.field+(h+h))+h)
private def ports := Expr.u * Expr.out + 3*(Expr.hash+Expr.out)
private def sourceRow (p : Profile) := Expr.lit (keyBits p+rowBits p) + Expr.slots
private def payloadBase (p : Profile) :=
  sel + (ports + (sourceRow p + (1+Expr.addr)))
private def detectorBase (p : Profile) :=
  let hw := sourceRow p +
    ((1+Expr.addr)+(Expr.payload+(Expr.lit (rowBits p)+(Expr.port+(Expr.port+3)))))
  sel + (ports+hw)

def bankNumber (idx : Counter In d f) (b : Fin (p.secBytes*8)) :
    Counter In d (fun j z r => bankPos p (N j) (f j z r) b) :=
  (num a sz sel).add ((Counter.const b.val).add ((Counter.const (p.secBytes*8)).mul idx))

def replyNumber (b : Fin (rowBits p)) :
    Counter In d (fun j _ _ => replyPos p (users j) (N j) b) :=
  (num a sz scan).add (Counter.const (keyBits p + b.val))

def flagNumber (slot : Counter In d f) :
    Counter In d (fun j z r => flagPos p (users j) (N j) (f j z r)) :=
  (num a sz scan).add ((Counter.const (keyBits p+rowBits p)).add slot)

def opNumber (b : Fin 20) :
    Counter In d (fun j _ _ => opPos p (users j) (Q j) (N j) b) :=
  (num a sz (payloadBase p)).add (Counter.const b.val)

def userNumber (idx : Counter In d f) :
    Counter In d (fun j z r => userPos p (widths j) (users j) (Q j) (N j) (f j z r)) :=
  let inner := (Counter.const (2*Source.frameWidth p)).add idx
  let work := (num a sz (3*(Expr.w+1))).add inner
  let ticks := (num a sz (4*Expr.q+1)).add work
  (num a sz (payloadBase p)).add ((Counter.const 20).add ticks)

def latchNumber (b : Source.Position p) :
    Counter In d (fun j _ _ => latchPos p (widths j) (users j) (Q j) (N j) b) :=
  userNumber a sz ((usersCount a sz).add (Counter.const (Rank.position b)))

def slotNumber (slot : Counter In d f) (b : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes)) :
    Counter In d (fun j z r => slotPos p (widths j) (users j) (Q j) (N j) (f j z r) b) :=
  let bit := (Physical.rowIndex (addressWidth p) (8*p.seedSEBytes) b).val
  let stride := 1+(addressWidth p+(1+8*p.seedSEBytes))
  let idx := (Counter.const bit).add ((Counter.const stride).mul slot)
  let tag := (Counter.const 1).add ((Counter.const (8*p.secBytes)).add idx)
  let entry := (num a sz (Expr.seed+(Expr.w+1))).add tag
  (num a sz (detectorBase p)).add ((Counter.const (portWidth p)).add entry)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
