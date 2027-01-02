import LanePosition
import LaneChoice
import FlatControl

/-! Every address in a fixed lane program is a public expression in the
    profile, source sizes and clock, followed by a fixed displacement. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen (Expr)
open private Mark.Route.Flat.number from FlatControl
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
variable {p : Profile} {users widths caps : ℕ → ℕ} {m d : ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]

local notation "In" => packetInput p users caps true

def positionScript (k : Site p m) : Counter In d (fun j _ _ => position a sz j k) := by
  cases k with
  | face i =>
    by_cases lt : i.val < Panel.raw p
    · exact ((Mark.Route.Flat.number a sz (d:=d) (Detector.offsetExpr p)).add
        (Counter.const i.val)).congr (by intro j x r _; rw [position,ite_eq_left lt])
    · exact (Counter.const (input:=In) (d:=d) (portWidth p+(i.val-Panel.raw p))).congr
        (by intro j x r _; rw [position,ite_eq_right lt])
  | cell i =>
    let base := Detector.offsetExpr p + (Expr.port + ((Expr.seed + (Expr.w+1)) + (1+Expr.out)))
    exact (Mark.Route.Flat.number a sz (d:=d) base).add
      (Counter.const (Physical.tableIndex m (addressWidth p) (Source.Translate.spill p) i).val)
  | aux i =>
    exact (Mark.Route.Flat.number a sz (d:=d) (Routing.history p + (2*Expr.q)*Expr.entry)).add
      (Counter.const (Fintype.equivFin (Extra p m) i).val)
  | tmp => exact Counter.const (portWidth p+Panel.width p)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
