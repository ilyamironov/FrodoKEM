import MonitorLayout
import MonitorPrintDetector
import SlimSeries
import AddressCounters
import AddressCost

/-! The five binary bodies on the common compact register. The only
parameter is one packet-dependent circuit used between the two port
transfers of every tick. It has no access to the phase, tick, probe,
private coefficients or shared table. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open AddressWire.Factory (Block Core Stream Image)
open AddressWire.Binary (encode encode_append)
open AddressWire (Instr)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Stack (bindReg under)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
local notation "size" => placeWidth a sz
local notation "Q" => a.uniform.time
local notation "N" => fun i => wires p (W i) (U i) (C i) (Q i) (2*Q i)

structure Engine where
  code : ∀ i, Packet p (U i) (C i) → Block p (size i)
  print : Script In 0 (fun i z _ => encode (code i z))

def wire (i : ℕ) : Fin ((N) i) ↪ Fin (size i + 1) :=
  AddressWire.Install.interval (portWidth p) (by
    rw [placeWidth_eq]
    exact Nat.le_add_right (selectorBits p (W i) (U i) (C i) (Q i)) _)

def selector (back : Bool) (i : ℕ) (z : Packet p (U i) (C i)) (r : List ℕ) : Block p (size i) :=
  let xs := SynthReader.Selector.forward (W i) (2*Q i) z (a.code i z.1.keys)
    (a.uniform.length i z.1.keys) (Selector.phaseAt r) (atReg 0 r)
  AddressWire.Install.code (wire a sz i) ((if back then daggerBlock xs else xs).map Instr.legacy)

def selectorPrint (back : Bool) : Script In 3 (fun i z r => encode (selector a sz back i z r)) :=
  (MonitorPrint.emitAt (O:=fun _ => portWidth p) (wire a sz) (by intros;rfl)
    (Counter.const (portWidth p))
    (Selector.localRow a (pass:=Selector.phaseAt) (tick:=atReg 0) back)
    (PublicGen.Slim.byIndex a sz (PublicGen.Slim.pendingRows a sz) back)).congr (by
      intro i z r _
      rw [Selector.emitted]
      rfl)

variable (b : Engine a sz)

def core (i : ℕ) (z : Packet p (U i) (C i)) : AddressWire.Factory.Core p (size i) :=
  ⟨Routing.enter a sz i,Routing.leave a sz i,b.code i z⟩

def tick (i : ℕ) (z : Packet p (U i) (C i)) (r : List ℕ) :=
  (core a sz b i z).tick (selector a sz false i z r) (selector a sz true i z r)

def image (i : ℕ) (z : Packet p (U i) (C i)) : AddressWire.Factory.Image p (size i) where
  clock := Q i
  signal := indicator a sz i
  init := Routing.init a sz i
  step mode probe j := tick a sz b i z [j,probe,mode]
  detect := Detector.code a sz i z

def aroundPrint (back : Bool) : Script In 3 (fun i z r =>
    encode (Routing.enter a sz i ++ selector a sz back i z r ++ Routing.leave a sz i)) :=
  (((Script.lift (Routing.enterPrint a sz).printer).append
    (selectorPrint a sz back)).append (Script.lift (Routing.leavePrint a sz).printer)).congr (by
    intro i z r _
    rw [encode_append,encode_append])

def tickPrint : Script In 3 (fun i z r => encode (tick a sz b i z r)) :=
  (((aroundPrint a sz false).append (Script.lift b.print.printer)).append
    (aroundPrint a sz true)).congr (by
      intro i z r _
      simp only [tick,AddressWire.Factory.Core.tick,AddressWire.Factory.Core.around,core,encode_append])

variable {d : ℕ} {v : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}

def step (mode : ℕ) (probe : Counter In d v) :
    Script In (d+2) (fun i z r => encode ((image a sz b i z).step mode (v i z r.tail.tail) (atReg 1 r))) := by
  let inner := under (tickPrint a sz b) (d+2)
  let inner' : Script In (d+2+1+1+1) _ := by
    rw [show d+2+1+1+1 = 3+(d+2) by omega]
    exact inner
  let j := Counter.reg (input:=In) (d:=d+2+1+1) ⟨3,by omega⟩
  exact (bindReg (Counter.const mode)
    (bindReg probe.weaken.weaken.weaken (bindReg j inner'))).congr (by intros;rfl)

def detector (probe : Bool) (pos : Counter In d v) :
    Script In d (fun i z r => encode (Detector.code a sz i z (if probe then some (v i z r) else none))) := by
  let head := under (MonitorPrint.detector a sz probe) d
  let body : Script In (d+1) _ := by
    rw [show d+1=1+d by omega]
    exact head
  exact (bindReg pos body).congr (by intros;rfl)

def stream : AddressWire.Factory.Stream In (image a sz b) where
  count _ := (Counter.unary a.boundGen 2).congr (by intros;exact two_mul _)
  ticks _ := Counter.unary a.boundGen 4
  signal := (Counter.unary ((Wired.offsetExpr p).gen X).generate 1).congr
    (by intro i z r _;rw [one_mul,Wired.offset_eq];rfl)
  init := Routing.initPrint a sz
  step {_} mode {_} probe := step a sz b mode probe
  detector {_} probe {_} pos := detector a sz probe pos

def listing (i : ℕ) (z : Packet p (U i) (C i)) := (image a sz b i z).listing
def printers : AddressWire.Binary.Printers In (listing a sz b) := (stream a sz b).printers

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
