import MonitorAgreement
import MonitorQueries
import FreePrimitiveRun

/-! A per-packet bound on the coins needed for a physical trial.  This
uses the private calls of the parsed list, independent of the clock used
by the binary printer. The comparison is exact for each amplification
index, before taking a mixture over indices. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open Figure5MixtureSecurity SHAKEMatrix
open private Public.measure_win from SecurityProofs.Quantum.RewindIND
open private PrivateCoins.Program.iter from PrivateProgram
open private QuantumSearchOracle.mean_map from SecurityProofs.Quantum.SearchOracle
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 390000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

private theorem finite_trial {I : Type} [Fintype I] (m : Wire.OracleMonitor p I)
    (T : Table p) (t i : ℕ) (bound : (2*i+1)*m.program.calls ≤ t) :
    mean (flat (Coins p t)) (fun c =>
      Hybrid.win ((m.atTape (PrivateCoins.eval c)).trial T i)) =
    mean (flat (Tape p)) (fun h => Hybrid.win ((m.atTape h).trial T i)) := by
  refine exact_mean p (i:=inferInstance) t
    (fun h => Hybrid.win ((m.atTape h).trial T i)) ?_
  simp only [Shared.Monitor.trial,Public.measure_win]
  refine QuantumLimitedTables.mass_degree t m.hits
    (fun h => ((m.atTape h).execute i).run T (EuclideanSpace.single m.initial 1)) ?_
  intro k
  exact QuantumLimitedTables.widen
    (PrivateCoins.Program.iter m.program m.initial m.hits T i k m.initial) bound

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (b : Engine a sz)
    (j : ℕ) (z : Packet p (users j) (caps j)) (T : Table p)
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "c₀" => Program.calls (AddressWire.run (b.code j z))
local notation "m" => parsed a sz b j z AddressWire.run

def capacity (q u calls r : ℕ) :=
  (2*r+1)*((1+8*q)*(4*q)*calls + (8*q+2)*(2*u+1))

theorem exact_capacity (r : ℕ) :
    (2*r+1)*(m).program.calls = capacity Q U c₀ r :=
  congrArg ((2*r+1) * ·) (private_reads a sz b j z (Q+Q))

theorem capacity_le (r : ℕ) :
    capacity Q U c₀ r ≤ AddressWire.depth (AddressWire.Budget.g (printers a sz b) j) r := by
  rw [← exact_capacity]
  have eq : AddressWire.Budget.output (printers a sz b) j z =
      AddressWire.Binary.emit (listing a sz b j z) :=
    ((printers a sz b).uniform.withClock.1.generates j z).2
  unfold parsed
  rw [eq]
  exact (AddressWire.limit (listing a sz b j z) (Q+Q)
    (AddressWire.Budget.g (printers a sz b) j) r r le_rfl
    ((printers a sz b).uniform.withClock.1.length j z)).1

/-- A single bank suffices, even for the largest permitted draw. -/
theorem sampled (base : Ietf.Primitives) (k : ExecutesBody a sz b)
    (i r t : ℕ) (hi : i ≤ r) (ht : capacity Q U c₀ r ≤ t) :
    mean (flat (Bits (seedBits t (bits p)))) (fun s =>
      Hybrid.win ((actual a sz b j z (Wire.coefficients p t s)).trial T i)) =
    mean (flat (Tape p)) (fun h => Hybrid.win ((ideal a sz b j z h).trial T i)) := by
  have step : (2*i+1)*(m).program.calls ≤ t :=
    (Nat.mul_le_mul_right _ (show 2*i+1 ≤ 2*r+1 by omega)).trans
      ((exact_capacity a sz b j z r).le.trans ht)
  have result := finite_trial m T t i step
  rw [← Wire.uniform_coefficients p t,QuantumSearchOracle.mean_map] at result
  refine Eq.trans ?_ result
  apply congrArg (mean _)
  funext s
  exact congrArg Hybrid.win (trial_congr (k.agrees a sz b j z T base (Wire.coefficients p t s)) i)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
