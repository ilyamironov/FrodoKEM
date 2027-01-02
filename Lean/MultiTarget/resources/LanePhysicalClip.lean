import LanePhysicalStable
import LaneClip

/-! The short bank can reuse the physical prefix directly. The suffix
    is identical on all encoded labels, even if the source clock grows. -/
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

local notation "subtab" => tableWidth p A (count p Q)

theorem clipped_table_at (o : O) (x : target) (i : Fin subtab) (k : Fin (D+1))
    (hk : k.val = table₀+i.val) :
    (pt o x).2.2 k =
      Physical.rowBank cx (count p Q) (vis x).2.2 ((Physical.tableIndex (count p Q) A _).symm i) :=
  (table_at a sz j z o x (Fin.castLE (width_le p Q) i) k hk).trans
    (table_small p Q (vis x).2.2 i)

theorem clipped_spectator (o : O) (x y : target)
    (records_eq : Physical.records blank H x = Physical.records blank H y)
    (reply_eq : (vis x).1 = (vis y).1)
    (work_eq : (vis x).2.1.2.2.2 = (vis y).2.1.2.2.2)
    (k : Fin (D+1)) (not_raw : k.val < off ∨ off+(hw+Source.Translate.spill p) ≤ k.val)
    (not_table : k.val < table₀ ∨ table₀+subtab ≤ k.val) :
    (pt o x).2.2 k = (pt o y).2.2 k := by
  by_cases outside : k.val < table₀ ∨ table₀+tab ≤ k.val
  · exact spectator a sz j z o x y records_eq reply_eq work_eq k not_raw outside
  let i : Fin tab := ⟨k.val-table₀,by omega⟩
  have hi : subtab ≤ i.val := by dsimp [i]; omega
  have hk : k.val = table₀+i.val := by dsimp [i]; omega
  rw [table_at a sz j z o x i k hk,table_at a sz j z o y i k hk,
    table_rest p Q _ i hi,table_rest p Q _ i hi]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
