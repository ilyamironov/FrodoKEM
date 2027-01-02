import LanePosition
import LaneLayoutRoom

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
local notation "table₀" => off+(hw+(Source.Translate.width p W+(1+8*p.secBytes)))
local notation "aux₀" => hist + H*B
local notation "phys" => AddressWire.Space p (D+1)


private def startAt (o t b : ℕ) : Site p m → ℕ
  | .face k => if k.val < Panel.raw p then o+k.val else hw+(k.val-Panel.raw p)
  | .cell i => t+(tableIndex m A s₀ i).val
  | .aux i => b+(Fintype.equivFin (Extra p m) i).val
  | .tmp => hw+Panel.width p

private theorem finite_layout (o t b e : ℕ) (first : hw+Panel.width p < o)
    (second : o+Panel.raw p ≤ t) (third : t+tableWidth p A m ≤ b)
    (fourth : b+Fintype.card (Extra p m) ≤ e) :
    Function.Injective (startAt (p:=p) (m:=m) o t b) ∧
    ∀ i : Site p m, startAt o t b i ≤ e := by
  have ord : ∀ i : TableWire p A m, (tableIndex m A s₀ i).val < tableWidth p A m :=
    fun i => (tableIndex m A s₀ i).isLt
  have aux : ∀ i : Extra p m, (Fintype.equivFin (Extra p m) i).val < Fintype.card (Extra p m) :=
    fun i => (Fintype.equivFin _ i).isLt
  constructor
  · rintro (i|i|i|_) (j|j|j|_) h
    all_goals simp only [startAt] at h
    · apply congrArg Site.face
      apply Fin.ext
      split_ifs at h <;> omega
    · have := ord j; split at h <;> omega
    · have := aux j; split at h <;> omega
    · split at h <;> omega
    · have := ord i; split at h <;> omega
    · exact congrArg Site.cell ((tableIndex m A s₀).injective (Fin.ext (Nat.add_left_cancel h)))
    · have := ord i; omega
    · have := ord i; omega
    · have := aux i; split at h <;> omega
    · have := ord j; omega
    · exact congrArg Site.aux ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h)))
    · omega
    · split at h <;> omega
    · omega
    · omega
    · rfl
  · rintro (i|i|i|_) <;> simp only [startAt]
    · split <;> omega
    · have := ord i; omega
    · have := aux i; omega
    · omega

local notation "M" => count p Q
theorem position_ok :
    Function.Injective (position a sz j (m:=M)) ∧
    ∀ i : Site p M, position a sz j i ≤ D := by
  have e := Detector.decomposition a sz j
  let k := 1+(8*p.secBytes+(tab+(H*B+S)))
  change D = off+((hw+(Source.Translate.width p W+(k+1)))+ℓ+1) at e
  have space : hw+N ≤ off := Nat.le_add_right _ _
  have extra := aux_room p W Q
  have panel := panel_room p W U C Q
  have few := width_le p Q
  have history_eq : hist = off+(hw+(Source.Translate.width p W+(1+(8*p.secBytes+tab)))) := rfl
  dsimp only [k] at e
  exact finite_layout (m:=M) off table₀ aux₀ D (by omega)
    (by unfold Panel.raw Source.Translate.width; omega) (by omega) (by omega)

def layout : Lane.Layout p M (D+1) where
  pin := ⟨fun i => ⟨position a sz j i,Nat.lt_succ_of_le ((position_ok a sz j).2 i)⟩,
    fun _ _ h => (position_ok a sz j).1 (congrArg Fin.val h)⟩

theorem layout_val (i : Site p M) :
    position a sz j i = ((layout a sz j).pin i).val := rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
