import MonitorPrice
import AddressVerified

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (b : Engine a sz)
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "d" => placeWidth a sz j
local notation "driver" => printers a sz b
local notation "raw" => AddressWire.Budget.output driver j z

local notation "wg" => placeWidth_gen a sz
local notation "probeCount" => UniformGate.probes a
local notation "rounds" => fun i => 2^logWindow (UniformGate.probes a i)

def time (r : ℕ → ℕ) := AddressWire.Budget.time driver wg probeCount r
def space (r : ℕ → ℕ) := AddressWire.Budget.space driver wg probeCount r

theorem polynomial (r : ℕ → ℕ) (hr : Poly r) :
    Poly (time a sz b r) ∧ Poly (space a sz b r) :=
  AddressWire.Budget.polynomial driver wg probeCount r sz (probes_poly a) hr

open Figure5LimitedEncoding QuantumLimitedBitCost
local notation "clock" => AddressWire.Budget.g driver j
local notation "ls" => listing a sz b j z

/-- Pointwise account at any prefix of the actual machine run. The
charged parser returns exactly this monitor, and the seed capacity
covers the amplified query count even if the middle has private calls. -/
theorem paid (r : ℕ → ℕ) (k i : ℕ) (hk : k ≤ clock) (hi : i ≤ r j) :
    let n := AddressWire.depth clock (r j)
    let t := UniformGate.probes a j
    ∃ cost, AddressWire.Binary.Paid.read p d clock raw = some (ls,cost) ∧
      (2*i+1)*((AddressWire.decoded (p:=p) (w:=d) AddressWire.run raw).compile t).program.calls ≤ n ∧
      AddressWire.Budget.overhead driver wg j + clock + cost.time +
          (seedBits n (bits p) + AddressWire.fee n i ls) ≤ time a sz b r j ∧
      AddressWire.Budget.buffers driver wg j +
        ((driver).uniform.withClock.1.machine.run j (MatrixOracle.serial true z) k).space + cost.space +
        ((Storage.bits (AddressWire.Space p (d+1)) + (portWidth p+1) + Horner.scratch p (2*n) +
          seedBits n (bits p)) + (2*t+2 + (portWidth p + AddressWire.width p (d+1)))) ≤ space a sz b r j :=
  AddressWire.Budget.paid driver wg probeCount r j z k i hk hi

theorem explicit_bounds (r : ℕ → ℕ) (M : ℕ)
    (covers : AddressWire.Budget.Covers driver wg probeCount r j M) :
    time a sz b r j ≤ 6400*M^7 ∧ space a sz b r j ≤ 900*M^5 :=
  AddressWire.Budget.bounds driver wg probeCount r covers

/-- The cost claim is independent of semantic correctness. Even a circuit
with incorrect output must pay for all gates and the complete printer. -/
theorem overheads :
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time a sz b (fun _ => 0)) ∧ Poly (space a sz b (fun _ => 0))) ∧
    (Poly (time a sz b rounds) ∧ Poly (space a sz b rounds)) :=
  ⟨a.preservation sz.polynomial.1,polynomial a sz b _ (Poly.const 0),
    polynomial a sz b _ (window_poly (probes_poly a))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
