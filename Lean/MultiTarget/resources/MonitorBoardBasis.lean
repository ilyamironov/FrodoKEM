import MonitorRegister
import MonitorBoardColumn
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

variable (idx : Option ℕ) (h : Tape p) (T : Table p)
local notation "joint" => Routed.Joint.programs a j cap z h T
local notation "frame" => BitSparse.frame cx W Q S (Routed.Joint.Run.fits joint)
local notation "marked" => Finset.univ.filter (Control.Structural.test
    (Wire.PublicData.candidate (Prod.fst z)) (Routed.Joint.Run.tree joint) (Routed.Joint.Run.height joint) idx)
local notation "lamp" => AddressWire.signal p (indicator a sz j)

theorem result (base : Ietf.Primitives) (y : Physical.Label p W (Routed.Joint.Run.height joint)) (x : Z) :
    response a sz j z idx h T x ((frame).label y) ∈ lamp ↔ y ∈ marked := by
  simp only [AddressWire.signal,Finset.mem_filter,Finset.mem_univ,true_and,output]
  exact WideRead.Board.read_column S idx h T cx a j cap z base y _
    (WideRead.Board.read_moves W Q S z idx ops valid h T ((frame).label y)).hit

/-- All adaptive probes and the terminal outcome use the common signal.
The clean antecedent is discharged by the concrete layout. -/
theorem basis (base : Ietf.Primitives) :
    BasisTest (layout a sz j z h T) marked
      (Assembly.gate h T (AddressWire.run (code a sz j z idx))) lamp := by
  intro y _ out hy
  rw [label] at hy
  have m := moves a sz j z idx h T _ _ (placed_board a j (caps:=caps) ((frame).label y))
  rw [m.unique hy]
  exact result a sz j z idx h T base y _

variable {t : ℕ} (coin : Coins p t)
local notation "hc₀" => PrivateCoins.eval coin
local notation "jc" => Routed.Joint.programs a j cap z hc₀ T

theorem seeded_basis (base : Ietf.Primitives) :
    BasisTest (layout a sz j z hc₀ T)
      (Finset.univ.filter (Control.Structural.test z.1.candidate (jc).tree (jc).height idx))
      ((AddressWire.compile coin (code a sz j z idx)).run T) lamp := by
  intro y _ out hy
  rw [label] at hy
  have m := actual_moves a sz j z idx T _ _ coin
    (placed_board a j (caps:=caps) ((BitSparse.frame cx W Q S (jc).fits).label y))
  rw [m.unique hy]
  exact result a sz j z idx hc₀ T base y _

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
