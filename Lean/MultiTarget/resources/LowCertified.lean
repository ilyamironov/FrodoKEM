import LowMajorant

/-! Apply the paid monitor certificate with the public scale. Both the
machine and its size bounds are determined by the supplied engine. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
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
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (j : ℕ)
local notation "Q" => a.uniform.time j
local notation "w" => placeWidth a sz j
local notation "wg" => placeWidth_gen a sz
local notation "driver" => printers a sz b
local notation "g" => AddressWire.Budget.g driver j
local notation "steps" => UniformGate.probes a
local notation "q₀" => paddedCalls a sz b j

/-- Correspondence and cost of every printed packet, every prefix, and
every iteration in the public window. -/
theorem certified (k : ExecutesBody a sz b) (base : Ietf.Primitives)
    (ell : ℕ → ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^(ell j)) :
    let M := majorant a sz b ell j
    let n := Program.total mode q₀
    let t := UniformGate.probes a j
    MatrixOracle.Monitor.Corresponds a (fun _ : Unit => base) j (build a sz b j) ∧
    (∀ side, bitBranch a sz b j base q₀ (ell j) mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side) ∧
    ∀ (z : Packet p (U j) (C j)) (prefixLen : ℕ), prefixLen ≤ g →
    ∀ i : Fin (2^(ell j)), ∃ cost,
      AddressWire.Binary.Paid.read p w g (AddressWire.Budget.output driver j z) =
        some (listing a sz b j z,cost) ∧
      (2*i.val+1)*(parsed a sz b j z AddressWire.run).program.calls ≤ n ∧
      (∀ coin : Coins p n, ∀ tape, (parsed a sz b j z (AddressWire.seeded coin)).atTape tape =
        actual a sz b j z coin) ∧
      setupTime sz a j + ell j + (AddressWire.Budget.overhead driver wg j + g + cost.time +
          (seedBits n (bits p) + AddressWire.fee n i.val (listing a sz b j z))) ≤ 6516*M^7 ∧
      setupSpace sz a j + ell j + (AddressWire.Budget.buffers driver wg j +
        ((driver).uniform.withClock.1.machine.run j (MatrixOracle.serial true z) prefixLen).space +
        cost.space + ((Storage.bits (AddressWire.Space p (w+1)) + (portWidth p+1) +
          Horner.scratch p (2*n) + seedBits n (bits p)) +
          (2*t+2 + (portWidth p + AddressWire.width p (w+1))))) ≤ 1004*M^5 :=
  full_certificate a sz b j k base ell mode window _
    (majorant_covers a sz b ell j) (majorant_counters a sz b ell j)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
