import MonitorCertificate
import MonitorDataVerified

/-! The phase and cursor program needs coefficients only for the
detectors. The same packet-independent count sizes every physical draw. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
open Figure5LimitedEncoding (bits)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (j : ℕ)
local notation "Q" => a.uniform.time j
local notation "b" => engine a sz
local notation "calls₀" => (8*Q+2)*(2*U j+1)

theorem phase_calls (z : Packet p (U j) (C j)) :
    (parsed a sz b j z AddressWire.run).program.calls = calls₀ := by
  rw [parsed,private_reads,Program.weighted_calls,(engine_cost a sz j z 0).2.1,
    mul_zero,zero_add]

theorem phase_branch (base : Ietf.Primitives)
    (ok : ∀ i keys, ∀ op ∈ a.code i keys, supports op)
    (l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l) (side : Bool) :
    bitBranch a sz b j base (calls₀) l mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side :=
  physical_at a sz b j base (executes a sz ok) (calls₀)
    (fun z => (phase_calls a sz j z).le) l mode window side

theorem phase_execution (z : Packet p (U j) (C j)) (m r i : ℕ)
    (cov : PublicGen.Expr.Covers (PublicGen.ofFamily a sz) j m)
    (hl : 3*(W j+1) ≤ m) (hr : r ≤ m) (hi : i ≤ r) :
    let t := (2*r+1)*(calls₀)
    let w := placeWidth a sz j + 1
    t ≤ 198*m^4 ∧
      seedBits t (bits p) ≤ 396*m^5 ∧
      seedBits t (bits p) + AddressWire.fee t i (listing a sz b j z) ≤ 52000000000000*m^14 ∧
      Storage.bits (AddressWire.Space p w) + (portWidth p+1) + Horner.scratch p (2*t) +
        seedBits t (bits p) + (2*(Q+Q)+2+(portWidth p + AddressWire.width p w)) ≤ 141000000*m^10 := by
  have result := execution a sz b j z m r i cov ((engine_length a sz j z).le.trans hl) hr hi
  rw [← exact_capacity,phase_calls] at result
  exact result

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
