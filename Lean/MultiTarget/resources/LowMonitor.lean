import LowSwitch
import LowInvoiceBody

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (piece : Kind → Engine a sz)
    (j : ℕ)
local notation "engine₀" => guarded a sz piece
local notation "Q" => a.uniform.time j
local notation "w" => placeWidth a sz j
local notation "wg" => placeWidth_gen a sz
local notation "driver" => printers a sz engine₀
local notation "g" => AddressWire.Budget.g driver j
local notation "steps" => UniformGate.probes a
local notation "q₀" => paddedCalls a sz engine₀ j


local notation "ops" => fun r => wrap a sz r (piece r)

/-- A physical guard has no oracle gates, including in its erasing pass. -/
theorem guarded_queries (z : Packet p (U j) (C j)) {t : ℕ} (coin : Coins p t) :
    (AddressWire.run ((engine₀).code j z)).calls =
      4*U j + (schedule.map (fun r => (AddressWire.run ((piece r).code j z)).calls)).sum ∧
    (AddressWire.compile coin ((engine₀).code j z)).queries =
      4*(2*(Q+Q)+2) +
        (schedule.map (fun r => (AddressWire.compile coin ((piece r).code j z)).queries)).sum := by
  have e (r : Kind) (x y : ℕ) :
      (AddressWire.run ((ops r).code j z)).weighted x y 0 =
      (AddressWire.run ((piece r).code j z)).weighted x y 0 := by
    rw [wrap_code,AddressWire.weighted_append,AddressWire.weighted_append,
      Route.elementary_weighted _ (guard_elementary a sz j r),zero_add,add_zero]
  have result := body_queries a sz ops j z coin
  have sub (r : Kind) : (AddressWire.compile coin ((ops r).code j z)).queries =
      (AddressWire.compile coin ((piece r).code j z)).queries := by
    rw [AddressWire.queries,AddressWire.queries,e]
  simp only [Program.weighted_calls,sub,e] at result ⊢
  exact result

theorem guarded_corresponds (ok : ∀ r, ImplementsEnabled a sz r (piece r))
    (base : Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a (fun _ : Unit => base) j (build a sz engine₀ j) :=
  Machine.corresponds a sz engine₀ j _ ((guarded_body a sz piece ok).correct a sz engine₀ j)

theorem guarded_costs (ell : ℕ → ℕ) (h : Poly fun n => 2^(ell n)) :
    (Poly fun n => 6516*(majorant a sz engine₀ ell n)^7) ∧
    (Poly fun n => 1004*(majorant a sz engine₀ ell n)^5) ∧
    ∀ n, fullTime a sz engine₀ ell n ≤ 6516*(majorant a sz engine₀ ell n)^7 ∧
      fullSpace a sz engine₀ ell n ≤ 1004*(majorant a sz engine₀ ell n)^5 :=
  polynomial a sz ops ell h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
