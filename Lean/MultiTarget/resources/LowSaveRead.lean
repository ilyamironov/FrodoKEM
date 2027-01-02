import SelectWriteRows
import BitRecordSave

/-! Read the current reply from the detector board, leaving the selection
answer and every enclosing register field arbitrary. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open SelectWrite
open private SelectWrite.step_at from SelectWriteRows
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control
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
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "pt" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "m₀" => Classical.arbitrary (Field p)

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
local notation "read" => fun x : target => load (Assembly.Layout.label L x)

set_option linter.unusedSectionVars false

private def replyWire (i : Fin (8*p.secBytes)) : Fin (wd+1) :=
  WideRead.Board.src C (WideRead.wire p W Q S (u:=U)
    (Fin.natAdd (Source.Translate.width p W)
      (Fin.castSucc (Fin.natAdd 1 (Fin.castAdd (tab+(H*B+S)) i)))))

theorem reply_at (x : target) (i : Fin (8*p.secBytes)) (k : Fin (D+1))
    (hk : k.val = (off+(pt+(Source.Translate.width p W+1)))+i.val) :
    (read x).2.2 k = BitRecord.replyBits m₀ (Control.visible _ _ H x).1 i := by
  have e : k = address (replyWire a j (caps:=caps) i) := by
    apply Fin.ext
    rw [Detector.wires_val]
    simp only [replyWire,WideRead.Board.src,WideRead.wire,Fin.val_castAdd,Fin.val_natAdd,
      Fin.val_castSucc]
    omega
  rw [e,SelectWrite.step_at]
  simp only [replyWire,WideRead.Board.before,Fetch.view,Equiv.coe_fn_mk,WideRead.Board.src,WideRead.wire]
  erw [low]
  change concat (portCode p ((L).label x).1,((L).label x).2) (Fin.natAdd _ _) = _
  rw [high]
  simp only [BitSparse.frame,Physical.layout,Physical.label,Physical.extras]
  erw [high,low,high,low]
  rfl

theorem reply_blank (p : Profile) :
    BitRecord.replyBits (Classical.arbitrary (Field p)) (Classical.arbitrary (Field p)) =
      fun _ => false :=
  Physical.offset_zero _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
