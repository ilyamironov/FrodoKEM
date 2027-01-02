import LaneImage
import LaneCompose
import LaneBudget

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j))
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "X" => PublicGen.ofFamily a sz
local notation "D" => placeWidth a sz j
local notation "B" => entryWidth p W
local notation "H" => 2*Q
local notation "S" => BitSparse.Packed.reserveSize p W Q (SynthField.need p W)
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q H
local notation "right" => PublicGen.Expr.eval X (Routing.right p) j
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "hist" => PublicGen.Expr.eval X (Routing.history p) j
local notation "hw" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "J" => Coherent.Space p W Q (SynthField.need p W) ℓ
local notation "m₀" => Classical.arbitrary (Field p)
local notation "blank" => Physical.emptyEntry p W

local notation "address" => Detector.wires a sz j
local notation "L" => BitSparse.frame cx W Q S (d:=H) le_rfl
local notation "target" => Label p W H
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q (SynthField.need p W) ℓ («d»:=H) le_rfl
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o x => Detector.link a sz j z (cleanAt (opv o) x)
local notation "vis" => Control.visible (Base p W) (Entry p W) H
local notation "frame" => fun x : target => Prod.fst (Source.view p W (Prod.fst (Prod.snd (vis x))))
attribute [local irreducible] placeWidth WideRead.Board.tailWidth AddressWire.Bridge.exchange
local notation "ctr" => count p Q
local notation "table₀" => off+(hw+(Source.Translate.width p W+(1+8*p.secBytes)))
local notation "aux₀" => hist + H*B
local notation "phys" => AddressWire.Space p (D+1)

local notation "P" => layout a sz j
local notation "eng" => engineFrom a sz (layout a sz) (layout_val a sz)
local notation "c₀" => Physical.cost p W H
local notation "cap₀" => 2*(Q+Q)+1
local notation "markAt" => Low.flagged a sz j z
local notation "rawAt" => regAt a sz j z

variable (h : Tape p) (T : Table p)
local notation "logic" => Assembly.gate h T (AddressWire.run (Layout.code P))
local notation "op" => Coherent.output (w:=W) (Stage.context z h T) T (Prod.fst (Wire.splitTape p h))
  (Stage.blank p) H

theorem inactive (o : O) (x : target) :
    Moves (logic) (pt o x) (pt o x) := by
  have f := Moves.along ((mounted a sz j z o false).off h T x)
    (AddressWire.legacy_ok _ h T (AddressWire.empty p))
  rw [bus,flag_false] at f
  exact f

theorem active (i : ℕ) (x y : target) (hx : c₀ x ≤ cap₀) (hy : c₀ y ≤ cap₀) :
    let o : O := some (.lanePost,i)
    (logic) (Loader.vector (markAt o x true)) (markAt o y true) =
      (op) o (EuclideanSpace.single x 1) y := by
  intro o
  let t := Loader.vector (markAt o x true)
  let s : State (Register p (D+1)) := WithLp.toLp 2 fun k => t (AddressWire.empty p,k)
  have f := AddressWire.legacy_ok (P).program h T (AddressWire.empty p) s t (fun _ => rfl)
    (rawAt o true y)
  rw [bus] at f
  refine f.trans ?_
  rw [lane_row z h T i]
  apply (mounted a sz j z o true).on h T y (cost_clip Q y hy)
  exact fun k hk => in_column a sz j z o x k hx hk

theorem logical : Controlled a sz j z h T .lanePost (logic) := by
  constructor
  · intro o ho _ x hx y hy
    rcases o with _|⟨c,i⟩
    · contradiction
    cases c with
    | lanePost => exact active a sz j z h T i x y hx hy
    | _ => simp [kind] at ho
  · intro o _ _ x _
    exact inactive a sz j z h T o x

theorem enabled : ImplementsEnabled a sz .lanePost (eng) := by
  apply controlled_without_queryH
  · exact fun i packet h' T' => logical a sz i packet h' T'
  · intro i packet
    change AddressWire.Instr.queryH ∉ (layout a sz i).program.map AddressWire.Instr.legacy
    simp

theorem verified : Verified a sz .lanePost (wrapped a sz (layout a sz) (layout_val a sz)) :=
  wrap_ok a sz .lanePost _ (enabled a sz)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
