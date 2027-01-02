import MonitorOracle
import MonitorPins

/-! Compute the actual initialization mask from the nonzero fields
of the compact word. The selector and scan scratch regions have
varying lengths. Zero regions change only the offset of the next
printed field. The order agrees with the increasing mask sweep. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n m w : ℕ}
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))

local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
namespace Compact
open Compact.Placement
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange
namespace OracleKernel
open PublicGen
open UniformCircuit.Routine.Streaming (Counter)
open MatrixOracle.Packed (PacketBits)
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (encode encode_append)
local notation "In" => PacketBits p users caps
local notation "X" => ofFamily a sz
local notation "size" => placeWidth a sz
local notation "script" => UniformCircuit.Routine.Streaming.Script

namespace Start
open Physical.Suffix
open AddressWire.Mask (selected)
open PublicGen.Traces (wire start)
open AddressWire.Factory (Block)

def trace (p : Profile) (w x : ℕ) (v : Bits n) : Block p w :=
  start p w x ((selected v).map Fin.val)

private theorem split (n m : ℕ) : List.finRange (n+m) =
    (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  unfold List.finRange
  rw [List.ofFn_add,List.map_ofFn,List.map_ofFn]
  rfl

theorem split_selected (v : Bits n) (r : Bits m) :
    selected (concat (v,r)) =
      (selected v).map (Fin.castAdd m) ++ (selected r).map (Fin.natAdd n) := by
  unfold selected
  rw [split,List.filter_append,List.filter_map,List.filter_map]
  simp only [Function.comp_def,low,high]

theorem trace_cat (p : Profile) (w x : ℕ) (v : Bits n) (r : Bits m) :
    trace p w x (concat (v,r)) = trace p w x v ++ trace p w (x+n) r := by
  simp only [trace,start,split_selected,List.map_append,List.flatMap_append,List.flatMap_map,
    Fin.val_castAdd,Fin.val_natAdd,Nat.add_assoc]

theorem blank (n : ℕ) : selected (fun _ : Fin n => false) = [] := by
  simp [selected]

theorem trace_blank (p : Profile) (w x n : ℕ) :
    trace p w x (fun _ : Fin n => false) = [] := by
  rw [trace,blank]
  rfl

theorem padded (p : Profile) (v : Bits n) :
    AddressWire.Mask.code p (concat (v,fun _ : Fin 1 => false)) = trace p n 0 v := by
  have same (i : Fin n) : wire n i.val = Fin.castAdd 1 i :=
    Fin.ext (Traces.wire_val i.isLt)
  simp only [AddressWire.Mask.code,AddressWire.Mask.sweep,split_selected,blank,
    List.map_nil,List.append_nil,List.map_map,trace,start,List.flatMap_map,Traces.flip,
    Nat.zero_add,same,Function.comp_def]
  rw [List.map_eq_flatMap]

section
variable {A D : Type} {bit : A → Bool} (l : PortMap A bit n)

theorem resize (p : Profile) (w x : ℕ) (e : n = m) (v : A) :
    trace p w x ((l.resize e).put v) = trace p w x (l.put v) := by
  subst m
  rfl

theorem left (p : Profile) (w x : ℕ) (f : D ↪ Bits m) (v : D × A) :
    trace p w x ((l.left f).put v) =
      trace p w x (f v.1) ++ trace p w (x+m) (l.put v.2) :=
  trace_cat p w x _ _
end

def hdr (p : Profile) := portCode p (initial p 0).1
def priv (p : Profile) := port p (clear p)
def pub (p : Profile) := pair (publicAddr p) (raw (rowBits p)) (SynthScan.idle p)

private theorem tail_view (p : Profile) (s l : ℕ) :
    Wide.Common.view p s l (Wide.Common.blank p s l) = (fun _ => false,initial p _) := by
  have empty (r : ℕ) : Fetch.view p (portWidth p+s) r
      (fun _ => false,initial p _) = initial p _ := Prod.ext rfl Physical.concat_zero
  change Wide.Common.exchange p (portWidth p+2) l (portWidth p+s)
    (fun _ => false,initial p _) = _
  rw [← empty (portWidth p+2)]
  simp only [Wide.Common.exchange,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.symm_apply_apply]
  exact Prod.ext rfl (empty l)

theorem tail (p : Profile) (w x s l : ℕ) :
    trace p w x ((tailMap p s l).put (Wide.Common.blank p s l)) =
      trace p w (x+Wide.extra p) (hdr p) := by
  let t := Wide.Common.view p s l (Wide.Common.blank p s l)
  change trace p w x (concat (t.1,concat (portCode p t.2.1,t.2.2))) = _
  unfold t
  rw [tail_view]
  change trace p w x (concat ((fun _ : Fin (Wide.extra p) => false),
    concat (hdr p,fun _ : Fin ((portWidth p+s)+(l+1)) => false))) = _
  rw [trace_cat,trace_blank,List.nil_append,trace_cat,trace_blank,List.append_nil]

theorem selector (p : Profile) (w x n : ℕ) :
    trace p w x (UniformGate.binary p n (initial p n)) = trace p w x (hdr p) := by
  change trace p w x (concat (hdr p,fun _ : Fin n => false)) = _
  rw [trace_cat,trace_blank,List.append_nil]

theorem auxiliary (p : Profile) (w x u : ℕ) :
    trace p w x (aux p u (Free.zero p u)) =
      trace p w (x+u*(p.secBytes*8)) (priv p) ++
      trace p w (x+u*(p.secBytes*8)+(bits p+p.secBytes*8)) (priv p) := by
  change trace p w x (concat ((fun _ : Fin (u*(p.secBytes*8)) => false),
    concat (priv p,priv p))) = _
  rw [trace_cat,trace_blank,List.nil_append,trace_cat]

theorem scratch (p : Profile) (w x m : ℕ) :
    trace p w x (Placement.scan p m (SynthScan.zero p m)) = trace p w x (pub p) := by
  change trace p w x (concat (pub p,fun _ : Fin m => false)) = _
  rw [trace_cat,trace_blank,List.append_nil]

theorem address_blank (p : Profile) (w x k : ℕ) :
    trace p w x (addr k (fun _ => false)) = [] := trace_blank p w x (1+k)

theorem pins_blank (p : Profile) (w x u q y : ℕ) :
    trace p w x (pins p y u q (fun _ => false)) = [] := trace_blank p w x _

theorem row_blank (p : Profile) (w x k : ℕ) :
    trace p w x (raw k (fun _ => false)) = [] := trace_blank p w x k

def firstPort := selectBits + Expr.u*Expr.field
def secondPort := firstPort + hashBits
def tailPort (p : Profile) :=
  publicStart + (publicKey+Expr.lit (rowBits p)+Expr.slots) +
    (1+Expr.addr) + Expr.payload + Expr.lit (rowBits p) + Expr.lit (Wide.extra p)

def marks (p : Profile) (w k₁ k₂ k₃ k₄ k₅ : ℕ) :=
  trace p w 0 (hdr p) ++
    ((trace p w k₁ (priv p) ++ trace p w k₂ (priv p)) ++
      (trace p w k₃ (priv p) ++ (trace p w k₄ (pub p) ++ trace p w k₅ (hdr p))))

/-- The exact set-bit sweep has six fixed-profile intervals. The other
regions start at zero, including the padding bit after the board. -/
theorem board (p : Profile) (w u q l s n width : ℕ) :
    let x := portWidth p+n
    let y := bits p+p.secBytes*8
    let t := x + (u*(p.secBytes*8) + (y+y))
    let payload := Pulse.Payload.width (Source.frameWidth p) (Source.latchWidth p) (addressWidth p)
      (8*p.secBytes) w u (4*q)
    trace p width 0 ((packBoard p w u q l s n).put
      (initial p n,Free.zero p u,clear p,SynthScan.zero p (2*(q+q)+2),
       fun _ => false,fun _ => false,fun _ => false,Wide.Common.blank p s l)) =
      marks p width (x+u*(p.secBytes*8)) (x+u*(p.secBytes*8)+y) t (t+y)
        (t+y+(keyBits p+rowBits p+(2*(q+q)+2))+(1+addressWidth p)+payload+rowBits p+
          Wide.extra p) := by
  intro x y t payload
  simp only [packBoard,left,auxiliary,address_blank,pins_blank,row_blank,
    List.nil_append,Nat.zero_add]
  rw [selector,scratch,tail]
  rfl

theorem layout :
    startMask a sz j z =
      marks p (size j) (firstPort.eval X j) (secondPort.eval X j) (privateStart.eval X j)
        (publicStart.eval X j) ((tailPort p).eval X j) := by
  rw [startMask,run_eq]
  unfold Plan.pad
  rw [padded]
  unfold layoutBoard
  rw [resize]
  exact board p (widths j) (users j) (a.uniform.time j)
    (WideRead.Board.reserve p (widths j) (users j) (caps j) (a.uniform.time j))
    (WideRead.span p (widths j) (a.uniform.time j)
      (BitSparse.Packed.reserveSize p (widths j) (a.uniform.time j) (SynthField.need p (widths j))))
    (Packed.Tick.Sweep.wires p (widths j) (users j) (caps j) (a.uniform.time j) (2*a.uniform.time j))
    (size j)

variable (d : ℕ)

def chunk (e : Expr) (v : Bits n) :
    script In d (fun i _ _ => encode (trace p (size i) (e.eval X i) v)) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  exact Traces.startPrint (Address.number X d (placementExpr p))
    (Address.number X d e) ((selected v).map Fin.val)

/-- A single uniform machine prints the exact mask of the source
initial vector for both ports. No mask is passed as packet data. -/
def print : script In d (fun i v _ => encode (startMask a sz i v)) :=
  ((chunk a sz d 0 (hdr p)).append
    (((chunk a sz d firstPort (priv p)).append (chunk a sz d secondPort (priv p))).append
      ((chunk a sz d privateStart (priv p)).append
        ((chunk a sz d publicStart (pub p)).append (chunk a sz d (tailPort p) (hdr p)))))).congr (by
    intro i v r _
    rw [layout,marks]
    simp only [encode_append,show (0 : Expr).eval X i = 0 from rfl])

end Start

def fullScanPrint (d : ℕ) :
    script In d (fun i v _ => encode (scanFragment a sz i v).code) :=
  placedScanPrint a sz d (Start.print a sz d)

def fullDirectPrint (d : ℕ) :
    script In d (fun i v _ => encode (directFragment a sz i v).code) :=
  placedDirectPrint a sz d (Start.print a sz d)

end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
