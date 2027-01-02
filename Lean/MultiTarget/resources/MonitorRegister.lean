import MonitorBoardAction
import MonitorBoardCode
import MonitorBoardLayout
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
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Detector
open AddressWire.Install (Moves)
open WideRead.Board (outcome before)
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j
local notation "Reg" => Register p (WideRead.span p W Q S)
local notation "target" => AddressWire.Space p (d+1)

local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "inj" => Coherent.Synth.place_inj (p:=p) (u:=U) W Q k₀ ℓ

def link (x : P) := Wired.embed a sz j z (initial p N,zero p U,clear p,x)

theorem link_inj : Function.Injective (link a sz j z) := by
  intro x y h
  exact congrArg (fun v : Z => v.2.2.2) (Wired.injective a sz j z h)

def placed (v : Reg) : Z :=
  (initial p N,zero p U,clear p,Coherent.Synth.place W Q k₀ ℓ
    (Coherent.clean F₀ (Wide.Common.embed ℓ v)))

theorem placed_board (v : Reg) :
    board a j (caps:=caps) (placed a j (caps:=caps) v) = before W U cap Q S v := by
  dsimp only [board,placed,Coherent.Synth.place,Coherent.Synth.cleared,Coherent.clean,
    WideRead.Board.view,WideRead.Board.before]
  dsimp only [WideRead.Board.reserve,Shadow.raw]
  rw [Wide.Common.view_label]

variable (idx : Option ℕ) (h : Tape p) (T : Table p)
local notation "joint" => Routed.Joint.programs a j cap z h T
local notation "frame" => BitSparse.frame cx W Q S (Routed.Joint.Run.fits joint)
local notation "marked" => Finset.univ.filter (Control.Structural.test
    (Wire.PublicData.candidate (Prod.fst z)) (Routed.Joint.Run.tree joint) (Routed.Joint.Run.height joint) idx)
local notation "lamp" => AddressWire.signal p (indicator a sz j)

/-- The live layout is the existing sparse source layout, extended through
the coherent hardware, then through the selector and the two address buses. -/
def layout := Extend.lift (link_inj a sz j z)
  (Extend.lift inj (Extend.lift (Coherent.clean_inj (F:=F₀))
    (Wide.Common.layout cx W Q S ℓ (Routed.Joint.Run.fits joint))))

theorem label (y : Physical.Label p W (Routed.Joint.Run.height joint)) :
    (layout a sz j z h T).label y =
      Wired.embed a sz j z (placed a j (caps:=caps) ((frame).label y)) := by
  dsimp only [layout,Extend.lift,Wide.Common.layout,Function.comp_apply,link,placed]

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
