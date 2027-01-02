import PublicGenArithmetic
import SynthReaderFamily
import SynthFieldPiece
import RoutePackedCost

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
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Exact public dimensions for the packed scratch register, the detector
board and its reader, and the maximal selector board and its reader.
The selector row emitted by the existing compiler may have fewer live
history entries. The detector and startup widths are exact. -/
open BitSparse.Packed (reserveSize)

namespace Expr

def seed : Expr := .param .seed
def field : Expr := .param .field
def out : Expr := .param .out
def salt : Expr := .param .salt
def port : Expr := .param .port
def latch : Expr := .param .latch
def reply : Expr := .param .reply
def addr : Expr := .param .addr
def hash : Expr := .param .hash
def frame : Expr := .param .frame

def entry := 1 + (1 + ((frame + (w+1)) + (1+addr)) + out)
def slots := 2*(q+q)+2
def slot := addr+seed+2
def route :=
  2*((seed+1)*(slots*(2*addr+4)) + 2*((slots*slot)*(slots*(2*addr+10)))) +
    2*(slots*slot) + (seed+1)
def control := seed+(hash+(addr+(seed+(seed+3))))
def aux := 1+seed + ((1+seed)+slots*(1+(addr+(1+seed)))) + (3*route+2)
def need := 12*entry+12
def reserve := hash+(addr+(seed+(seed+3))) +
  ((1+(control+3))+(aux+(entry+3+need)))
def span := (seed+(w+1)) +
  (1+(out+(slots*(1+(addr+(1+seed)))+(2*q*entry+reserve)))) + 1

def answer := 2+((w+1)+(u+(latch+(1+addr))))
def compact := 3*(w+1)+u+reply+1+latch
def tag := 4+((1+addr)+reply)
def register := 1+(compact+((2*q+2)*tag+((q+1)+(1+(u*c+(u*c+answer))))))
def gate := u*c*(latch*2+7)+15
def stage := register*(2*gate+1)
def last := answer*5
def deviceSpace := q*((3*stage+2)+register)+(3*last+2)
def scratch := 3*(register*9)+2+(register+deviceSpace)
def totalTime := 2*(78*(register*9))+(q*(2*(78*stage))+78*last)

def costA := hash*(2*(u*2+1)+1)
def costSlot := 2*(field+out+salt+latch+field)+11
def costD := u*(u*c*(costSlot+1)+2)+(w+1)*2+4
def costC := 2*costD+1
def tmp := hash+(3*costA+2+(3*costC+2))
def total := u*c*(8*hash+4*field+18)+1
def tail := answer+(1+(field+(scratch+((total+1)+tmp))))
def detector := port+span+(u*field+tail)+1
def rows := (q+q)+1
def ops := (u*(field+8)+(6*total+1))+totalTime+78*costA+1+78*costC

def b := 4*q
def payload := 20+(b+1)+3*(w+1)+2*frame+u+latch+(1+addr)+out
def clock := (2*((b+1)+1))*((b+1)*(b+1))
def cell := register+(clock+payload)
def routing := u*c*(latch*2+2)+((w+1)*((w+1)*(w+1)))*3+20
def unitSize := gate+(clock*(routing+2)+2)
def bill := cell*(2*unitSize+1)
def sweep := (q+1)*(2*(78*bill))+78*(payload*3)
def space := (q+1)*((3*bill+2)+cell)+(3*(payload*3)+2)
def selector (n : Expr) := n*entry+(payload+space)
def passes := (1+((q+q)+(q+q)))*(4*q)

def scale (width count limit : Expr) := count+width+limit+(23+2*port)+6
def cap (width limit : Expr) := ((3*width+6)*(limit+1))*(23+2*port)

variable (z : Input) (i : ℕ)

def K := reserveSize z.p (z.w i) (z.q i) (SynthField.need z.p (z.w i))

theorem reserve_eq : reserve.eval z i = K z i := by
  unfold K reserveSize BitSparse.Packed.spare
  rw [BitSparse.Packed.exact_scratch, SynthField.need_bits]
  rfl

theorem span_eq : span.eval z i = WideRead.span z.p (z.w i) (z.q i) (K z i) := by
  rw [← reserve_eq]
  rfl

theorem detector_eq : detector.eval z i =
    WideRead.Board.width z.p (z.w i) (z.u i) (z.c i) (z.q i) (K z i) + 1 := by
  unfold WideRead.Board.width Shadow.raw
  rw [← span_eq]
  rfl

theorem rows_eq : rows.eval z i = SynthReader.Detector.count (z.q i) := rfl

theorem ops_eq : ops.eval z i =
    WideRead.Board.operations z.p (z.w i) (z.u i) (z.c i) (z.q i) := rfl

theorem selector_eq (n : Expr) : (selector n).eval z i =
    Source.Adaptive.Readout.Packed.Tick.Sweep.wires z.p (z.w i) (z.u i) (z.c i) (z.q i) (n.eval z i) := rfl

theorem sweep_eq : sweep.eval z i =
    Source.Adaptive.Readout.Packed.Tick.time z.p (z.w i) (z.u i) (z.c i) (4*z.q i) (z.q i) := rfl

theorem passes_eq : passes.eval z i = SynthReader.Selector.count (z.q i) := rfl

theorem scale_eq (a b d : Expr) : (scale a b d).eval z i =
    SynthReader.scale z.p (a.eval z i) (b.eval z i) (d.eval z i) := rfl

theorem cap_eq (a d : Expr) : (cap a d).eval z i =
    SynthReader.cap z.p (a.eval z i) (d.eval z i) := rfl

end Expr
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
