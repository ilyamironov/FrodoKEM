import SelectWriteRows
import SelectWriteView
import LowGuard

/-! Positions of the raw source frame, sparse rows and clean scratch in a
    canonical instruction column on the physical register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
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
local notation "table₀" => off+(hw+(Source.Translate.width p W+(1+8*p.secBytes)))

set_option linter.unusedSectionVars false
attribute [local irreducible] placeWidth WideRead.Board.tailWidth

theorem data_at (o : O) (x : target) (i : Fin (wd+1)) :
    (pt o x).2.2 (address i) = (WideRead.Board.before W U C Q S ((L).label x)).2 i :=
  SelectWrite.before a sz j z (Free.zero p U) (SynthScan.zero p (2*(Q+Q)+2))
    (fun _ => false) (opv o) ((L).label x) i

private theorem binary_at (o : O) (x : target) (i : Fin (hw+frame₀)) (k : Fin (D+1))
    (hk : k.val = off+i.val) :
    (pt o x).2.2 k = concat (portCode p ((L).label x).1,((L).label x).2) i := by
  let f := WideRead.Board.src (p:=p) (w:=W) (u:=U) (q:=Q) (k:=S) C (.inl i)
  have e : k = address f := by
    apply Fin.ext
    rw [Detector.wires_val]
    exact hk
  rw [e,data_at]
  simp only [f,WideRead.Board.before,Fetch.view,Equiv.coe_fn_mk,WideRead.Board.src]
  erw [low]
  rfl

theorem raw_at (o : O) (x : target) (i : Fin (hw+Source.Translate.spill p)) (k : Fin (D+1))
    (hk : k.val = off+i.val) :
    (pt o x).2.2 k = concat (portCode p (Source.Translate.divide p (frame x)).1,
      (Source.Translate.divide p (frame x)).2) i := by
  revert hk
  refine Fin.addCases ?_ ?_ i
  · intro r hk
    rw [binary_at a sz j z o x (Fin.castAdd frame₀ r) k hk,low,low]
    rfl
  intro r hk
  let n := Physical.extra p W A (2*(Q+Q)) H S + 1
  let f := Fin.natAdd hw (Fin.castAdd n (Fin.castAdd (W+1) r))
  rw [binary_at a sz j z o x f k hk]
  simp only [f,BitSparse.frame,Physical.layout,Physical.label,Source.Translate.reorder,
    Source.Translate.extend,Equiv.trans_apply,Equiv.coe_fn_mk]
  erw [high,low,low,high]

theorem table_at (o : O) (x : target) (i : Fin tab) (k : Fin (D+1))
    (hk : k.val = table₀+i.val) :
    (pt o x).2.2 k =
      Physical.rowBank cx (2*(Q+Q)) (vis x).2.2 ((Physical.tableIndex (2*(Q+Q)) A _).symm i) := by
  let f := Fin.natAdd hw (Fin.natAdd (Source.Translate.width p W)
      (Fin.castSucc (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes) (Fin.castAdd (H*B+S) i)))))
  rw [binary_at a sz j z o x f k (by
    simp only [f,Fin.val_natAdd,Fin.val_castSucc,Fin.val_castAdd]; omega)]
  simp only [f,BitSparse.frame,Physical.layout,Physical.label,Physical.extras]
  erw [high,high,low,high,high,low]

theorem spare_at (o : O) (x : target) (k : Fin (D+1))
    (lo : hist+H*B ≤ k.val) (hi : k.val < hist+H*B+S) : (pt o x).2.2 k = false := by
  let i : Fin S := ⟨k.val-(hist+H*B),by omega⟩
  let f := Fin.natAdd hw (Fin.natAdd (Source.Translate.width p W)
    (Fin.castSucc (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes)
      (Fin.natAdd tab (Fin.natAdd (H*B) i))))))
  rw [binary_at a sz j z o x f k (by
    have h : hist = off+(hw+(Source.Translate.width p W+(1+(8*p.secBytes+tab)))) := rfl
    simp only [f,i,Fin.val_natAdd,Fin.val_castSucc]; omega)]
  simp only [f,BitSparse.frame,Physical.layout,Physical.label,Physical.extras]
  erw [high,high,low,high,high,high,high]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
