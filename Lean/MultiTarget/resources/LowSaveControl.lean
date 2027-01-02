import LowSavePlace
import LowSaveRead
import FlatHistory
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open SelectWrite
open Structural.Control AddressWire.Install
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open FreeDetect (Port clear)
open Physical.Suffix
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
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
local notation "A" => addressWidth p
local notation "B" => entryWidth p W
local notation "H" => 2*Q
local notation "S" => BitSparse.Packed.reserveSize p W Q (SynthField.need p W)
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q H
local notation "cx" => BitRecord.Select.direct p
local notation "right" => PublicGen.Expr.eval X (Routing.right p) j
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "hist" => PublicGen.Expr.eval X (Routing.history p) j
local notation "pt" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "J" => Coherent.Space p W Q (SynthField.need p W) ℓ
local notation "m₀" => Classical.arbitrary (Field p)
local notation "blank" => Physical.emptyEntry p W

variable (ext : Aux p (users j))
    (flags : SynthScan.Scratch p (2*(a.uniform.time j+a.uniform.time j)+2))
    (pick : Val (addressWidth p) → Bool)
    (v : Coherent.Pins.Code p (widths j) (users j) (a.uniform.time j) → Bool)
local notation "front" => fun r : Register p frame₀ =>
  (initial p N,ext,clear p,(flags,pick,v,(fun _ : Fin (rowBits p) => false),Wide.Common.embed ℓ r))
local notation "load" => fun r : Register p frame₀ => Wired.embed a sz j z (front r)
local notation "address" => Detector.wires a sz j
local notation "L" => BitSparse.frame cx W Q S (d:=H) le_rfl
local notation "target" => Label p W H

local notation "base₀" => pt+(Source.Translate.width p W+(1+(8*p.secBytes+tab)))

set_option linter.unusedSectionVars false


local notation "board" => Save.Place.board (Save.place a sz j)
local notation "rows" => BitRecord.history m₀ H
local notation "fmt" => BitRecord.replyFormat p W
local notation "reply" => fun x : target => BitRecord.replyBits m₀ (Prod.fst (Control.visible _ _ H x))
local notation "bundle" => fun x : target =>
  (flags,pick,v,(fun _ : Fin (rowBits p) => false),Wide.Common.embed ℓ (Assembly.Layout.label L x))
local notation "read" => fun x : target => Wired.embed a sz j z (initial p N,ext,clear p,bundle x)
local notation "init₀" => Prod.fst (initial p 0)
local notation "encoded" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "pin₀" => Sum.inl (18 : Fin 20)

theorem opcode (x : target) : (read x).2.2 (board).op = v pin₀ := by
  have e : (board).op = PublicGen.Traces.wire D (right+(Detector.rankPin a j pin₀).val) := by
    have h : (Detector.rankPin a j pin₀).val = 18 := by
      change Rank.position (pin₀ : Pulse.Payload.Pin p W U (4*Q)) = _
      simp
    have lim := SelectWrite.phase a sz j
    have fit := SelectWrite.room a sz j
    apply Fin.ext
    rw [h,PublicGen.Traces.wire_val (by omega)]
    rfl
  rw [e]
  dsimp only [Wired.embed]
  rw [Detector.read_pin]

theorem clock (x : target) (i : Fin H) :
    (read x).2.2 ((board).time i) = v (.inr (.inl ⟨i.val,by omega⟩)) := by
  let r : F₀ := .inr (.inl ⟨i.val,by omega⟩)
  have e : (board).time i = PublicGen.Traces.wire D (right+(Detector.rankPin a j r).val) := by
    have h : (Detector.rankPin a j r).val = 20+i.val := by
      change Rank.position (r : Pulse.Payload.Pin p W U (4*Q)) = _
      simp [r]
    have lim := SelectWrite.phase a sz j
    have fit := SelectWrite.room a sz j
    apply Fin.ext
    rw [h,PublicGen.Traces.wire_val (by omega)]
    change right+20+i.val = _
    omega
  rw [e]
  dsimp only [Wired.embed]
  rw [Detector.read_pin]

theorem hot (x : target) (idx : ℕ)
    (eq : v = encoded (some (.saveReply,idx))) (i : Fin H) :
    ((read x).2.2 (board).op && (read x).2.2 ((board).time i)) = decide (i.val = idx) := by
  rw [opcode,clock,eq]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
