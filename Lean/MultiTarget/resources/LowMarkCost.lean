import LowMarker
import RouteMarkCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- An explicit profile-independent constant for a single traversal.
It is a depth bound, not an estimate of practical gate counts. -/
def traversal := 74 * 7 ^ 11238

def coreBound (u : ℕ) :=
  u*3*traversal + 78*(2*(2*u^2+5*u+1)+1) + u*3*traversal

def markerBound (p : Profile) (u : ℕ) :=
  Route.routeGates p u + coreBound u + Route.routeGates p u

theorem core_bound {p : Profile} {u n k : ℕ} (B : Board p u n k) :
    (mark B).length ≤ coreBound u := by
  have each (r : Fin u × Fin 3) : (checkBit B r).length ≤ traversal := by
    rw [checkBit,List.length_map,List.length_map]
    exact (length_le ..).trans (Nat.mul_le_mul_left 74
      (Nat.pow_le_pow_right (by decide) (depth_bound p r.2)))
  have pass := Route.flat_bound (visits u) (checkBit B) each
  rw [visits_length] at pass
  rw [mark,List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add pass ((Route.place_length ..).trans
    (Nat.mul_le_mul_left 78 (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (summary_size u)) 1)))) pass

theorem marker_explicit (p : Profile) (u : ℕ) :
    markerBound p u =
      (312+3744*pinCount p)*u^2 + (780+6*traversal+89076*pinCount p)*u + 234 := by
  unfold markerBound coreBound Route.routeGates Route.routeBound
  ring
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

theorem marker_length : (code a sz j z i).length ≤ markerBound p U := by
  rw [code,List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (load_bound a sz j z i) (core_bound _))
    (load_bound a sz j z i)

theorem marker_charge (fee : ℕ) :
    AddressWire.charge fee (code a sz j z i) ≤ markerBound p U :=
  (Route.elementary_price _ (code_elementary a sz j z i) fee).trans (marker_length a sz j z i)

theorem marker_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (code a sz j z i)).calls = 0 ∧
    (AddressWire.compile coin (code a sz j z i)).queries = 0 :=
  Route.elementary_queries _ (code_elementary a sz j z i) coin

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
