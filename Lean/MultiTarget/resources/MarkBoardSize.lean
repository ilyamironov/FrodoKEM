import MarkBridge
import MarkCircuit
import MarkPinCount

/-! Bound the whole product representation used by the mark bridge.
The full typed board is charged, even at the flag position cleared in
the spectator. The lane is charged separately, including its buses. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem together {I K : Type} [Fintype I] [Fintype K] {a b : ℕ}
    (left : Storage.bits I ≤ a) (right : Storage.bits K ≤ b) :
    Storage.bits (I × K) ≤ a + b := by
  unfold Storage.bits at *
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at *
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul left right

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
local notation "retained" => fun i => laneQubits p (placeWidth a sz i) 0

theorem retained_poly : Poly retained :=
  (Poly.const (portWidth p)).add ((Poly.const (AddressWire.extra p)).add
    (((placeWidth_poly a sz).add (Poly.const 0)).add (Poly.const 1)))

private theorem formula_poly (p : Profile) {u : ℕ → ℕ} (hu : Poly u) :
    Poly fun i => (formula p (u i)).size := by
  let t := test p
  have prior := hu.mul (Poly.const (t.matchesRow.size+2))
  have owner := (((Poly.const (t.matchesRow.size+t.ciphertext.size)).add prior).add
    (Poly.const 3)).add (Poly.const 1)
  have size : Poly (fun i => bound t (u i)) :=
    ((hu.mul (Poly.const (t.ask.size+1))).add (hu.mul owner)).add (Poly.const 1)
  exact size.of_le (fun i => expression_size t (u i))

theorem slot_qubits_poly :
    Poly fun j => laneQubits p (placeWidth a sz j) 0 +
      pinQubits p (users j) (formula p (users j)).size :=
  (retained_poly a sz).add (pinQubits_poly p sz.polynomial.1 (formula_poly p sz.polynomial.1))

variable (j : ℕ) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "P" => Coherent.Synth.Hardware p W U Q (SynthField.need p W)
  (WideRead.Board.reserve p W U (caps j) Q)
local notation "board" => Port p × Bank p U × P

include z in
theorem retained_qubits :
    Storage.bits board ≤ laneQubits p (placeWidth a sz j) 0 :=
  (Nat.clog_mono_right 2 (Fintype.card_le_of_injective _ (SelectScan.packed_inj a sz j z))).trans
    (lane_qubits p (placeWidth a sz j) 0)

include z in
theorem board_qubits (n k : ℕ) :
    Storage.bits (board × AddressWire.Space p (n+k+1)) ≤
      laneQubits p (placeWidth a sz j) 0 + laneQubits p n k :=
  together (retained_qubits a sz j z) (lane_qubits p n k)

include z in
theorem slot_qubits :
    Storage.bits (board × AddressWire.Space p (width p U)) ≤
      laneQubits p (placeWidth a sz j) 0 + pinQubits p U (formula p U).size :=
  together (retained_qubits a sz j z) (pin_qubits p U (formula p U).size)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
