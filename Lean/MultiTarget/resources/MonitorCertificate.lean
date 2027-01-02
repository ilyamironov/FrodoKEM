import MonitorPhysical
import MonitorExecution
import MonitorKernelBridge
import MonitorGenerated

/-! The semantic and resource statements below refer to exactly the same
printer. The bit stream is the measured output of the padded machine.
Only the selected body needs a semantic witness. -/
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

/-- The draw, decoder, actual physical trial and memory charge share
a single seed length. Every prefix of the printer is covered. -/
theorem certificate (k : ExecutesBody a sz b) (base : Ietf.Primitives)
    (l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l)
    (R : ℕ → ℕ) (hr : R j = 2^l-1)
    (M : ℕ) (covers : AddressWire.Budget.Covers driver wg steps R j M) :
    let n := Program.total mode q₀
    let t := UniformGate.probes a j
    MatrixOracle.Monitor.Corresponds a (fun _ : Unit => base) j (build a sz b j) ∧
    (∀ side, bitBranch a sz b j base q₀ l mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side) ∧
    ∀ (z : Packet p (U j) (C j)) (prefixLen : ℕ), prefixLen ≤ g →
    ∀ i : Fin (2^l), ∃ cost,
      AddressWire.Binary.Paid.read p w g (AddressWire.Budget.output driver j z) =
        some (listing a sz b j z,cost) ∧
      (2*i.val+1)*(parsed a sz b j z AddressWire.run).program.calls ≤ n ∧
      (∀ coin : Coins p n, ∀ tape, (parsed a sz b j z (AddressWire.seeded coin)).atTape tape =
        actual a sz b j z coin) ∧
      AddressWire.Budget.overhead driver wg j + g + cost.time +
          (seedBits n (bits p) + AddressWire.fee n i.val (listing a sz b j z)) ≤ 6400*M^7 ∧
      AddressWire.Budget.buffers driver wg j +
        ((driver).uniform.withClock.1.machine.run j (MatrixOracle.serial true z) prefixLen).space +
        cost.space + ((Storage.bits (AddressWire.Space p (w+1)) + (portWidth p+1) +
          Horner.scratch p (2*n) + seedBits n (bits p)) +
          (2*t+2 + (portWidth p + AddressWire.width p (w+1)))) ≤ 900*M^5 := by
  intro n t
  refine ⟨corresponds a sz b j _ (k.correct a sz b j),padded_branch a sz b j base k l mode window,?_⟩
  intro z prefixLen hp i
  have hi : i.val ≤ R j := by have := i.isLt; omega
  obtain ⟨cost,e,f,ht,hs⟩ := paid a sz b j z R prefixLen i.val hp hi
  obtain ⟨xt,xs⟩ := explicit_bounds a sz b j R M covers
  have hn : n = AddressWire.depth g (R j) := by rw [hr]; exact padded_depth a sz b j l mode window
  rw [hn]
  exact ⟨cost,e,f,fun coin => seeded_at_any_tape a sz b j z coin,ht.trans xt,hs.trans xs⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
