import RouteBoardPos
import MonitorBoardPorts
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "X" => PublicGen.ofFamily a sz
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Z" => Register p N × Aux p U × Port p × P
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
local notation "anc" => (fun r : board₀ => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "pack" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

open PublicGen.Traces (wire_val)
local notation "dst₀" => PublicGen.Expr.eval X (Routing.right p) j
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "payload" => Packed.Tick.payloadWidth p W U (4*Q)

private def pinWire (b : F₀) : Fin (D+1) :=
  PublicGen.Traces.wire D (dst₀+(Detector.rankPin a j b).val)

omit hu hc in
private theorem pin_pos (b : F₀) :
    (pinWire a sz j b).val = payloadStart p U Q N + Rank.position b := by
  have h : dst₀ + payload ≤ D := (Routing.fits a sz j).swapRight
  have k : (Detector.rankPin a j b).val < payload := (Detector.rankPin a j b).isLt
  rw [pinWire,wire_val (by omega)]
  rfl

private def opPin (b : Fin 20) : F₀ := .inl b
private def userPin (v : Fin U) : F₀ := .inr (.inr (.inr (.inr (.inl v))))
private def latchPin (b : Source.Position p) : F₀ :=
  .inr (.inr (.inr (.inr (.inr (.inl b)))))

omit hu hc in
private theorem op_pos (b : Fin 20) :
    (pinWire a sz j (opPin a j b)).val = opPos p U Q N b := by rw [pin_pos];rfl

omit hu hc in
private theorem user_pos (v : Fin U) :
    (pinWire a sz j (userPin a j v)).val = userPos p W U Q N v.val := by
  rw [pin_pos]
  simp only [userPin,userPos,Rank.position_inr,Rank.position_inl,
    Rank.position_fin,Fintype.card_fin,Fintype.card_prod]

omit hu hc in
private theorem latch_pos (b : Source.Position p) :
    (pinWire a sz j (latchPin a j b)).val = latchPos p W U Q N b := by
  rw [pin_pos]
  simp only [latchPin,latchPos,userPos,Rank.position_inr,Rank.position_inl,
    Fintype.card_fin,Fintype.card_prod]

omit hu hc in
theorem op_lt (b : Fin 20) : opPos p U Q N b < D+1 :=
  (op_pos a sz j b) ▸ (pinWire a sz j (opPin a j b)).isLt

omit hu hc in
theorem user_lt (v : Fin U) : userPos p W U Q N v.val < D+1 :=
  (user_pos a sz j v) ▸ (pinWire a sz j (userPin a j v)).isLt

omit hu hc in
theorem latch_lt (b : Source.Position p) : latchPos p W U Q N b < D+1 :=
  (latch_pos a sz j b) ▸ (pinWire a sz j (latchPin a j b)).isLt


theorem op_value (i : Fin M) (x : board₀) (b : Fin 20) (k : Fin (D+1)) (eq : k.val = opPos p U Q N b) :
    (pack x).2.2 k = values a j (caps:=caps) i x (.op b) := by
  rw [show k = pinWire a sz j (opPin a j b) from Fin.ext (eq.trans (op_pos a sz j b).symm)]
  exact Detector.read_pin a sz j z (anc x) (opPin a j b)

theorem user_value (i : Fin M) (x : board₀) (v : Fin U) (k : Fin (D+1)) (eq : k.val = userPos p W U Q N v.val) :
    (pack x).2.2 k = values a j (caps:=caps) i x (.user v) := by
  rw [show k = pinWire a sz j (userPin a j v) from Fin.ext (eq.trans (user_pos a sz j v).symm)]
  exact Detector.read_pin a sz j z (anc x) (userPin a j v)

theorem latch_value (i : Fin M) (x : board₀) (b : Source.Position p) (k : Fin (D+1)) (eq : k.val = latchPos p W U Q N b) :
    (pack x).2.2 k = values a j (caps:=caps) i x (.latch b) := by
  rw [show k = pinWire a sz j (latchPin a j b) from Fin.ext (eq.trans (latch_pos a sz j b).symm)]
  exact Detector.read_pin a sz j z (anc x) (latchPin a j b)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
