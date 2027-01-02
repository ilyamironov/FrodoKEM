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

open Physical.Suffix
private theorem low_inv {n m : ℕ} (x : Bits (n+m)) (i : Fin n) :
    ((@concat n m).symm x).1 i = x (Fin.castAdd m i) := by
  obtain ⟨⟨b,c⟩,rfl⟩ := (@concat n m).surjective x
  rw [Equiv.symm_apply_apply,low]

private theorem high_inv {n m : ℕ} (x : Bits (n+m)) (i : Fin m) :
    ((@concat n m).symm x).2 i = x (Fin.natAdd n i) := by
  obtain ⟨⟨b,c⟩,rfl⟩ := (@concat n m).surjective x
  rw [Equiv.symm_apply_apply,high]

local notation "SB" => SlotGates.Slot (addressWidth p) (8*p.seedSEBytes)
private def dbIndex (p : Profile) (w q k : ℕ) (i : Fin (2*(q+q)+2))
    (b : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes)) : Fin (WideRead.span p w q k) :=
  Fin.natAdd (Source.Translate.width p w)
    (Fin.castSucc (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes)
      (Fin.castAdd (2*q*Physical.entryWidth p w+k)
        (Physical.tableIndex (2*(q+q)) (addressWidth p) (8*p.seedSEBytes) (i,b))))))

private theorem table_bit (p : Profile) (w q k : ℕ)
    (i : Fin (2*(q+q)+2)) (b : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes))
    (x : Bits (WideRead.span p w q k)) :
    x (dbIndex p w q k i b) =
      SynthScan.table p w (addressWidth p) (2*(q+q)) (2*q) k x (i,b) := by
  simp only [SynthScan.table,low_inv,high_inv]
  rfl

private def dbWire (i : Fin M) (b : SB) : Fin (D+1) :=
  Detector.wires a sz j (WideRead.Board.src C
    (WideRead.wire p W Q S (u:=U) (dbIndex p W Q S i b)))

omit hu hc in
private theorem db_pos (i : Fin M) (b : SB) :
    (dbWire a sz j i b).val = slotPos p W U Q N i.val b := by
  rw [dbWire,Detector.wires_val]
  simp only [WideRead.Board.src,WideRead.wire,dbIndex,Fin.val_castAdd,Fin.val_castSucc,Fin.val_natAdd]
  rfl

omit hu hc in
theorem slot_lt (i : Fin M) (b : SB) : slotPos p W U Q N i.val b < D+1 :=
  (db_pos a sz j i b) ▸ (dbWire a sz j i b).isLt

theorem slot_value (i : Fin M) (x : board₀) (b : SB) (k : Fin (D+1))
    (eq : k.val = slotPos p W U Q N i.val b) :
    (pack x).2.2 k = values a j (caps:=caps) i x (.slot b) := by
  rw [show k = dbWire a sz j i b from Fin.ext (eq.trans (db_pos a sz j i b).symm)]
  unfold dbWire
  refine (Detector.read a sz j z (anc x) _).trans ?_
  simp only [Detector.board,WideRead.Board.view,Wide.Common.view,Wide.Common.exchange,
    Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Fetch.view,Equiv.coe_fn_mk,
    WideRead.Board.src,WideRead.wire]
  erw [low,low_inv]
  exact table_bit p W Q S i b (fun t => x.2.2.2.2.2.2.2.2 (Wide.pin p (WideRead.span p W Q S) t))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
