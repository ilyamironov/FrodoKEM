import MonitorPins
import MonitorBoardWidth
import WidePrintBoot

/-! The physical routing around the selected instruction. Both passes
access the same history interval. The payload is exchanged, so these
operations are defined even if the destination contains data. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Routing
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming (Counter)
open AddressWire.Factory (Block)
open AddressWire.Binary (encode)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
local notation "size" => placeWidth a sz
local notation "program" => Routine.Streaming.Script
open Expr (port selector u q out addr payload seed entry)

def records := 2*q*entry
def left := port+records
def right (p : Profile) :=
  let row := Expr.lit (rowBits p)
  let key := 1+(seed+seed)
  let ports := u*out+3*(Expr.hash+out)
  (port+selector (2*q)) + (ports+((key+row+Expr.slots)+(1+addr)))
def prefixWidth := seed+(Expr.w+1)+(1+(out+Expr.slots*(1+(addr+(1+seed)))))
def history (p : Profile) := Detector.offsetExpr p + (port+prefixWidth)

/-- These inequalities certify all transfer indices before the last
scratch wire and prove that the two ends of each transfer are disjoint. -/
structure Fits (w port history count src dst width offset : ℕ) : Prop where
  copyLeft : port+count ≤ w
  copyRight : history+count ≤ w
  copyApart : port+count ≤ history
  swapLeft : src+width ≤ w
  swapRight : dst+width ≤ w
  swapApart : src+width ≤ dst
  header : offset+port ≤ w

private theorem split (p n l g b s r e f h m k a : ℕ) :
    let x := p+(n+(l+g))
    let d := x+(b+(s+r))
    let o := x+(b+(s+(r+(l+(e+(p+(p+3)))))))
    let mem := p+(h+(1+(m+(k+(n+a))))+1)
    let work := (f+1)+(p+(mem+(p+3)))
    let w := x+(b+(s+(r+(l+(e+work)))) )
    Fits w p (o+(p+(h+(1+(m+k))))) n (p+n) d l o := by
  dsimp only
  constructor <;> omega

omit hu hc in
theorem fits (i : ℕ) :
    Fits (size i) (port.eval X i) ((history p).eval X i) (records.eval X i)
      (left.eval X i) ((right p).eval X i) (payload.eval X i) ((Detector.offsetExpr p).eval X i) := by
  let row := Expr.lit (rowBits p)
  let key := 1+(seed+seed)
  exact split (port.eval X i) (records.eval X i) (payload.eval X i) (Expr.space.eval X i)
    ((u*out+3*(Expr.hash+out)).eval X i) ((key+row+Expr.slots).eval X i) ((1+addr).eval X i)
    (row.eval X i) ((u*Expr.field+Expr.tail).eval X i) ((seed+(Expr.w+1)).eval X i)
    (out.eval X i) ((Expr.slots*(1+(addr+(1+seed)))).eval X i) (Expr.reserve.eval X i)

def pattern (p : Profile) := (Shadow.Print.setBits p).reverse.map Fin.val

def init (i : ℕ) := Traces.start p (size i) ((Detector.offsetExpr p).eval X i) (pattern p)
def copy (i : ℕ) := Traces.bank false p (size i) ((history p).eval X i)
  (port.eval X i) (records.eval X i)
def swap (i : ℕ) := Traces.bank true p (size i) (left.eval X i)
  ((right p).eval X i) (payload.eval X i)

def initPrint : program In 0 (fun i _ _ => encode (init a sz i)) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  exact Traces.startPrint (Address.number X 0 (placementExpr p))
    (Address.number X 0 (Detector.offsetExpr p)) (pattern p)

def copyPrint : program In 0 (fun i _ _ => encode (copy a sz i)) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  exact Traces.bankPrint false (Address.number X 0 (placementExpr p))
    (Address.number X 0 (history p)) (Address.number X 0 port) (Address.number X 0 records)

def swapPrint : program In 0 (fun i _ _ => encode (swap a sz i)) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  exact Traces.bankPrint true (Address.number X 0 (placementExpr p))
    (Address.number X 0 left) (Address.number X 0 (right p)) (Address.number X 0 payload)

def enter (i : ℕ) := copy a sz i ++ swap a sz i
def leave (i : ℕ) := swap a sz i ++ copy a sz i

def enterPrint : program In 0 (fun i _ _ => encode (enter a sz i)) :=
  ((copyPrint a sz).append (swapPrint a sz)).congr (by intros;rw [enter,AddressWire.Binary.encode_append])

def leavePrint : program In 0 (fun i _ _ => encode (leave a sz i)) :=
  ((swapPrint a sz).append (copyPrint a sz)).congr (by intros;rw [leave,AddressWire.Binary.encode_append])

omit hu hc in
theorem init_length (i : ℕ) : (init a sz i).length ≤ portWidth p := by
  rw [init,Traces.start_length,pattern,List.length_map,List.length_reverse]
  exact Shadow.Print.count p

omit hu hc in
theorem lengths (i : ℕ) :
    (enter a sz i).length = records.eval X i + 3*payload.eval X i ∧
    (leave a sz i).length = records.eval X i + 3*payload.eval X i := by
  simp only [enter,leave,copy,swap,List.length_append,Traces.bank_length,
    Bool.false_eq_true,ite_false,ite_true,one_mul,Nat.add_comm]
  trivial

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Routing
