import RouteCharged
import RouteLower

/-! Growth of actual printer output storage as well as both metered
resource functions, even with zero amplification. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit

namespace Lower

variable (p : Profile) [LinearOrder (Derive p)]
abbrev sizes := Fixed.dimensions 1 1
abbrev diagonal (n : ℕ) := atSize (emptyFamily p) sizes n

theorem cost_floor (n : ℕ) (z : Packet p 1 1) (l : ℕ → ℕ) :
    2^n ≤ (diagonal p n).uniform.time n ∧
    2^n ≤ haltSpace (diagonal p n) n z ∧
    2^n ≤ MatrixOracle.time sizes (emptyFamily p) (diagonal p n) l n ∧
    2^n ≤ MatrixOracle.space sizes (emptyFamily p) (diagonal p n) l n := by
  have h : 2^n ≤ ((diagonal p n).words n z).length := by
    rw [diagonal,emitted]
    exact exponential n z
  have lim := prices (emptyFamily p) sizes n (diagonal p n) l z
  exact ⟨h.trans ((diagonal p n).uniform.length n z),h.trans (token_floor n (diagonal p n) z).1,
    h.trans lim.1,h.trans lim.2⟩

open private MatrixOracle.Printed.not_poly_two from MatLength

theorem not_efficient (l : ℕ → ℕ) :
    ¬ Poly (fun i => (diagonal p i).uniform.time i) ∧
    ¬ Poly (fun i => haltSpace (diagonal p i) i (packet p)) ∧
    ¬ Poly (fun i => MatrixOracle.time sizes (emptyFamily p) (diagonal p i) l i) ∧
    ¬ Poly (fun i => MatrixOracle.space sizes (emptyFamily p) (diagonal p i) l i) := by
  have h (i : ℕ) := cost_floor p i (packet p) l
  exact ⟨fun t => MatrixOracle.Printed.not_poly_two (t.of_le fun i => (h i).1),
    fun s => MatrixOracle.Printed.not_poly_two (s.of_le fun i => (h i).2.1),
    fun t => MatrixOracle.Printed.not_poly_two (t.of_le fun i => (h i).2.2.1),
    fun s => MatrixOracle.Printed.not_poly_two (s.of_le fun i => (h i).2.2.2)⟩

end Lower

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
