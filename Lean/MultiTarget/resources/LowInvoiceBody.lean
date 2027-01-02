import LowDispatch
import LowBudget
import AddressParseCostBound

/-! The assembled body has a fixed prefix and eight printer-supplied
blocks. Count every call regardless of the branch in the live column.
The suffix bounds follow from the clocks of the actual supplied printers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open UniformCircuit.Routine.Streaming
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 170000
set_option Elab.async false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange selection assemble sequence
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (piece : Kind → Engine a sz) (j : ℕ) (z : Packet p (users j) (caps j))
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "W" => widths j
local notation "D" => placeWidth a sz j
local notation "M" => 2*(Q+Q)+2
local notation "xs" => Engine.code (assemble a sz piece) j z
local notation "rest" => sequence a sz piece schedule

theorem body_weighted (v x : ℕ) :
    (AddressWire.run xs).weighted v x 0 = (4*U*v + 4*M*x) +
      (schedule.map (fun r => (AddressWire.run ((piece r).code j z)).weighted v x 0)).sum := by
  have flat (rs : List Kind) :
      (AddressWire.run (rs.flatMap fun r => (piece r).code j z)).weighted v x 0 =
      (rs.map (fun r => (AddressWire.run ((piece r).code j z)).weighted v x 0)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,AddressWire.weighted_append,ih,List.map_cons,List.sum_cons]
  rw [exact_code,AddressWire.weighted_append,selection_weighted,flat]

theorem body_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run xs).calls =
      4*U + (schedule.map (fun r => (AddressWire.run ((piece r).code j z)).calls)).sum ∧
    (AddressWire.compile coin xs).queries =
      4*M + (schedule.map (fun r => (AddressWire.compile coin ((piece r).code j z)).queries)).sum := by
  rw [Program.weighted_calls,AddressWire.queries,body_weighted,body_weighted]
  have eq : (fun r => (AddressWire.compile coin ((piece r).code j z)).queries) =
      (fun r => (AddressWire.run ((piece r).code j z)).weighted 0 1 0) :=
    funext fun r => AddressWire.queries coin ((piece r).code j z)
  rw [eq]
  constructor
  · simp only [Program.weighted_calls,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  · rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one]

def bodyPrinter : Uniform (packetInput p users caps true)
    (fun i packet => AddressWire.Binary.encode ((assemble a sz piece).code i packet)) :=
  (assemble a sz piece).print.uniform
def suffixCap := (rest).print.uniform.time j / 2
def bodyLength := gateCap a j + suffixCap a sz piece j
def bodyCharge (fee : ℕ) := runTime p U Q W fee + suffixCap a sz piece j * AddressWire.rate p fee

theorem body_cost (fee : ℕ) :
    (xs).length ≤ bodyLength a sz piece j ∧
    AddressWire.charge fee xs ≤ bodyCharge a sz piece j fee := by
  let ys := (rest).code j z
  have cap : ys.length ≤ suffixCap a sz piece j := by
    have lower := (AddressWire.Binary.encode_lb ys).trans ((rest).print.uniform.length j z)
    unfold suffixCap
    omega
  have price : AddressWire.charge fee ys ≤ suffixCap a sz piece j * AddressWire.rate p fee :=
    (Nat.le_of_succ_le_succ (AddressWire.bill_bound ys fee)).trans (Nat.mul_le_mul_right _ cap)
  obtain ⟨len,cost⟩ := physical a sz j z fee
  rw [exact_code,← sequence_code,List.length_append,AddressWire.charge_append]
  exact ⟨Nat.add_le_add len cap,Nat.add_le_add cost price⟩

attribute [local irreducible] bodyPrinter
local notation "machine₀" => bodyPrinter a sz piece

/-- Recover the actual concatenation and the number of token records
consumed by the instrumented decoder from the one printed bit string. -/
private theorem recover_body (machine : Uniform (packetInput p users caps true)
    (fun i packet => AddressWire.Binary.encode ((assemble a sz piece).code i packet))) :
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧ raw.length ≤ machine.time j ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    AddressWire.Binary.Paid.loop p D (machine.time j) raw.length raw =
      some (xs,AddressWire.Binary.Paid.count xs) ∧
    AddressWire.Binary.Paid.count xs * MatrixOracle.Demand.Binary.stride p ≤ raw.length := by
  intro sim raw
  have out : raw = AddressWire.Binary.encode xs := (machine.generates j z).2
  refine ⟨(machine.generates j z).1,out,?_⟩
  rw [out]
  exact ⟨machine.length j z,AddressWire.Binary.parse_encode xs,AddressWire.Binary.Paid.loop_ok _ xs _ le_rfl,
    AddressWire.Binary.Paid.count_le xs⟩

theorem body_parse :
    let machine := machine₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧ raw.length ≤ machine.time j ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    AddressWire.Binary.Paid.loop p D (machine.time j) raw.length raw =
      some (xs,AddressWire.Binary.Paid.count xs) ∧
    AddressWire.Binary.Paid.count xs * MatrixOracle.Demand.Binary.stride p ≤ raw.length :=
  recover_body a sz piece j z machine₀

theorem body_uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (machine₀).time ∧ Poly (bodyLength a sz piece) ∧
    Poly (fun i => bodyCharge a sz piece i (f i)) := by
  have rate : Poly (fun i => AddressWire.rate p (f i)) :=
    (Poly.const (localRate (portWidth p) + (6*(8*p.seedSEBytes)+1))).add
      (finite_coins hf (Poly.const (bits p))).1
  have cap : Poly (suffixCap a sz piece) :=
    (rest).print.uniform.polynomial.of_le (fun _ => Nat.div_le_self _ _)
  obtain ⟨len,cost,_,_⟩ := dimensions a sz hf
  exact ⟨(machine₀).polynomial,len.add cap,cost.add (cap.mul rate)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
