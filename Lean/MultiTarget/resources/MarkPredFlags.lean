import MarkPredicate
import SelectRow

/-! Factor the actual marker for a scan slot. The decoded operand,
bank row and reply are arbitrary. No consistency assumption about the
database encoding or the shared table is used. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

section Generic
variable {I : Type} {u m : ℕ} [NeZero u]
    (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
    (dg : I → Fin u → Field p) (who : I → Fin u)
    (ct : I → Figure5Profile.Body p) (salt : I → Salt p) (rows : I → SynthScan.Rows p m)
    (x : I) (i : Fin m) (ans : Bits (rowBits p))
local notation "ins" => inputs keys A (dg x) (who x) (ct x) (salt x) (rows x i) ans

theorem synth_flags_iff :
    SynthScan.flags keys A dg who ct salt rows x i ans = true ↔
      (∃ j : Fin u, chosen (ins j) = true) ∧
      ∃ j : Fin u, same (ins j) = true ∧ body (ins j) = true ∧
        ∀ k, k < j → same (ins k) ≠ true :=
  test_iff keys A (dg x) (who x) (ct x) (salt x) (rows x i) ans
end Generic

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "W" => widths j
local notation "U" => users j
local notation "Q" => a.uniform.time j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "M" => 2*(Q+Q)+2
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "rows₀" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
def rowInputs (b : Bank p U) (x : Y) (i : Fin M) (ans : Bits (rowBits p)) :
    Fin U → Input p :=
  let arg := Coherent.Synth.operand (w:=W) z (dec x.1)
  inputs z.1.keys z.2 (Free.uncode b) arg.1 arg.2.1 arg.2.2 (rows₀ x i) ans

theorem flags_iff (b : Bank p U) (x : Y) (i : Fin M) (ans : Bits (rowBits p)) :
    SelectScan.flags a j z b x i ans = true ↔
      (∃ r : Fin U, chosen (rowInputs a j z b x i ans r) = true) ∧
      ∃ r : Fin U, same (rowInputs a j z b x i ans r) = true ∧
        body (rowInputs a j z b x i ans r) = true ∧
        ∀ k, k < r → same (rowInputs a j z b x i ans k) ≠ true := by
  let arg := Coherent.Synth.operand (w:=W) z (dec x.1)
  exact test_iff z.1.keys z.2 (Free.uncode b) arg.1 arg.2.1 arg.2.2 (rows₀ x i) ans

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
