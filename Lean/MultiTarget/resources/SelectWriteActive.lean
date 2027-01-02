import SelectWriteInput
import SelectWriteView
import SelectWriteEffect
import SelectWriteCost

/-! A physical select write, leaving the scanned address and the whole
live controller intact. In particular the original values are available
for uncomputing the scan. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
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


local notation "board" => Place.board (place a sz j)
local notation "rows" => BitRecord.history m₀ H
local notation "fmt" => BitRecord.selectionFormat m₀ W
local notation "result" => BitRecord.Select.resultBits pick
local notation "bundle" => fun x : target =>
  (flags,pick,v,(fun _ : Fin (rowBits p) => false),Wide.Common.embed ℓ (Assembly.Layout.label L x))
local notation "read" => fun x : target => Wired.embed a sz j z (initial p N,ext,clear p,bundle x)
local notation "init₀" => Prod.fst (initial p 0)
local notation "encoded" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)

private theorem same_data (u : Place n m b d) (v w : Bits n) (r : Header p) (x : Bits m)
    (a : Fin d → Bits b) (agree : Stable u.rows (d*b) v w) :
    u.board.data r v x a = u.board.data r w x a := by
  unfold Board.data
  refine UniformGate.Placement.put_eq _ _ _ _ rfl
    (fun k => (UniformGate.Placement.read _ _ _ k).symm) ?_
  intro k outside
  rw [UniformGate.Placement.outside _ _ _ _ outside]
  apply agree
  by_contra h
  let j : Fin (d*b+BitRecord.aux b) := ⟨k.val-u.rows,by omega⟩
  apply outside (Fin.natAdd m j)
  apply Fin.ext
  change (u.pins (Fin.natAdd m j)).val = _
  rw [u.rows_at]
  dsimp only [j]
  omega

attribute [local irreducible] placeWidth register WideRead.Board.tailWidth

theorem active {t : ℕ} (coin : Coins p t) (T : Table p) (user : Fin U)
    (ct : Source.Cipher p) (idx : ℕ) (x : target)
    (hv : v = encoded (some (.select user ct,idx)))
    (hp : pick = value (cx).encode (Coherent.Synth.chosen coin T z (some (.select user ct,idx)) x)) :
    Moves (gate (PrivateCoins.eval coin) T (AddressWire.run (code a sz j))) (read x)
      (read (Coherent.Synth.update W coin T z (some (.select user ct,idx)) x)) := by
  let y := Coherent.Synth.update W coin T z (some (.select user ct,idx)) x
  have same := off_history a sz j z ext flags pick v x y
    (Coherent.Synth.unchanged W coin T z (some (.select user ct,idx)) x).symm
  have inp := original a sz j z ext flags pick v x
  have out := original a sz j z ext flags pick v y
  have controls := hot a sz j z ext flags pick v x user ct idx hv
  obtain ⟨h₀,h₁⟩ := ready a sz j z ext flags pick v x
  dsimp only [Wired.embed] at same inp out h₀ h₁ controls
  have eq := (same_data (place a sz j) _ _ init₀ result (rows y) same).trans out
  have step := (board).run_sweep p fmt (PrivateCoins.eval coin) T (AddressWire.empty p)
    init₀ _ h₀ h₁ result (rows x) idx controls
  have upd : rows y = if h : idx < H then changeRow fmt ⟨idx,h⟩ result (rows x) else rows x := by
    rw [hp,BitRecord.Select.bridge cx (BitRecord.Select.aligned p)]
    exact record_update z coin T user ct idx x
  rw [←upd,inp,eq] at step
  dsimp only [Wired.embed]
  exact step

theorem cost (fee x y : ℕ) :
    (code a sz j).length ≤ H*(225*BitRecord.gateBound B) ∧
    AddressWire.charge fee (code a sz j) ≤ H*(225*BitRecord.gateBound B) ∧
    (AddressWire.run (code a sz j)).weighted x y 0 = 0 :=
  (board).cost p fmt fee x y

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
