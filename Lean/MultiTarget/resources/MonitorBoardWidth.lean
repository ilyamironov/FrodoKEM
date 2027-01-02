import PublicPlacementWidth
import MonitorBoard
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
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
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
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact
open PublicGen

namespace Detector
local notation "X" => PublicGen.ofFamily a sz
local notation "D" => WideRead.Board.width p W U cap Q S

/-- Offset of the first detector wire, measured from the first work bit.
No subtraction is required by the printer. -/
def offsetExpr (p : Profile) : PublicGen.Expr :=
  let row := PublicGen.Expr.lit (rowBits p)
  let key := 1 + (Expr.seed + Expr.seed)
  let select := Expr.port + Expr.selector (2*Expr.q)
  let ports := Expr.u*Expr.out + 3*(Expr.hash+Expr.out)
  let work := Expr.port+(Expr.port+3)
  let hw := (key+row+Expr.slots) + ((1+Expr.addr)+(Expr.payload+(row+work)))
  select + (ports+hw)

private theorem split_width (a b c d e f g h i l : ℕ) :
    a+(b+(c+(d+(e+(f+((g+1)+(h+(i+l)))))))) =
      a+(b+(c+(d+(e+(f+(h+l)))))) + (i+g+1) := by omega

theorem decomposition :
    placeWidth a sz j = (offsetExpr p).eval X j + (D+1) := by
  have he : Expr.detector.eval X j = D+1 := Expr.detector_eq X j
  rw [← he,placeWidth]
  let row := PublicGen.Expr.lit (rowBits p)
  exact split_width
    ((Expr.port + Expr.selector (2*Expr.q)).eval X j)
    ((Expr.u*Expr.out + 3*(Expr.hash+Expr.out)).eval X j)
    ((1+(Expr.seed+Expr.seed)+row+Expr.slots).eval X j)
    ((1+Expr.addr).eval X j) (Expr.payload.eval X j) (row.eval X j)
    ((Expr.u*Expr.field+Expr.tail).eval X j)
    (Expr.port.eval X j) ((Expr.port+Expr.span).eval X j) ((Expr.port+3).eval X j)

theorem fit : D+1 ≤ placeWidth a sz j := by
  rw [decomposition]
  exact Nat.le_add_left _ _

theorem offset_eq : (offsetExpr p).eval X j = placeWidth a sz j - (D+1) := by
  rw [decomposition,Nat.add_sub_cancel]

def wires := AddressWire.Install.high (fit a sz j)

@[simp] theorem wires_val (i : Fin (D+1)) :
    (wires a sz j i).val = (offsetExpr p).eval X j + i.val := by
  rw [wires,AddressWire.Install.high_val,offset_eq]

end Detector
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
