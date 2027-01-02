import FreePrimitive

/-! The same seed length used in the cost formula suffices for all
amplified trials through the specified iteration count. Each trial
reuses its sampled coefficients for every forward and inverse call. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Primitive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Figure5MixtureSecurity SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open private Public.measure_win from SecurityProofs.Quantum.RewindIND
open private PrivateCoins.Program.iter from PrivateProgram
open private QuantumSearchOracle.mean_map from SecurityProofs.Quantum.SearchOracle
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8500
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {I : Type} [Fintype I]

theorem trial_mean (u q r : ℕ) (m : Wire.OracleMonitor p I) (T : Table p)
    (calls : m.program.calls ≤ (1+8*q)*(4*q)*(4*u+10)+(8*q+2)*(2*u+2))
    (j : ℕ) (hj : j ≤ r) :
    mean (flat (Coins p (depth u q r))) (fun coin =>
      Hybrid.win ((m.atTape (PrivateCoins.eval coin)).trial T j)) =
    mean (flat (Tape p)) (fun h => Hybrid.win ((m.atTape h).trial T j)) := by
  refine exact_mean p (i:=inferInstance) (depth u q r)
    (fun h => Hybrid.win ((m.atTape h).trial T j)) ?_
  simp only [Shared.Monitor.trial,Public.measure_win]
  refine QuantumLimitedTables.mass_degree (depth u q r) m.hits
    (fun h => ((m.atTape h).execute j).run T (EuclideanSpace.single m.initial 1)) ?_
  intro k
  exact QuantumLimitedTables.widen
    (PrivateCoins.Program.iter m.program m.initial m.hits T j k m.initial)
    (Nat.mul_le_mul (show 2*j+1 ≤ 2*r+1 by omega) calls)

theorem sampled_trial (u q r : ℕ) (m : Wire.OracleMonitor p I) (T : Table p)
    (calls : m.program.calls ≤ (1+8*q)*(4*q)*(4*u+10)+(8*q+2)*(2*u+2))
    (j : ℕ) (hj : j ≤ r) :
    mean (flat (Bits (seedBits (depth u q r) (bits p)))) (fun z =>
      Hybrid.win ((m.atTape (PrivateCoins.eval (seed p u q r z))).trial T j)) =
    mean (flat (Tape p)) (fun h => Hybrid.win ((m.atTape h).trial T j)) := by
  rw [← trial_mean u q r m T calls j hj,← Wire.uniform_coefficients p (depth u q r),
    QuantumSearchOracle.mean_map]
  rfl

/-- The full coefficient bank is shared by all choices of j. Only the
realized private reads are charged on a shorter trial. -/
theorem window_bound (w u c q r x y : ℕ) (m : Wire.OracleMonitor p I) (h : Tape p)
    (calls : m.program.calls = (1+8*q)*(4*q)*(4*u+10)+(8*q+2)*(2*u+2))
    (le : m.program.weighted (rate p u q r) x y ≤ passPrice p w u c q (rate p u q r) x y)
    (j : ℕ) (hj : j ≤ r) :
    setup p u q r + (((m.atTape h).execute j).charge x y +
      depth u q j * rate p u q r - depth u q j * y) ≤ charge p w u c q r x y := by
  have eq := repriced m h j (rate p u q r) x y
  rw [calls] at eq
  refine (congrArg (fun d => setup p u q r + d) eq).trans_le ?_
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul (by omega) le)
    (Nat.mul_le_mul_right y (by omega))) _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Primitive
