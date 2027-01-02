import LowLayout
import LowSummary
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

theorem work_width (u : ℕ) : 3*(2*u^2+5*u+1)+2 ≤ work u := by
  unfold work
  ring_nf
  omega

def circuit : Board p U (D+1) (work U) where
  input := src a sz j
  bit := memo a sz j
  out := Route.flag a sz j i
  stack := tmp a sz j
  bits := memo_inj a sz j
  fresh := tmp_inj a sz j
  apart := src_ne_memo a sz j
  clean := src_ne_tmp a sz j
  sep := fun t => src_ne_flag a sz j t i
  free := memo_ne_tmp a sz j
  far := fun t => memo_ne_flag a sz j t i
  endFree := fun t => (tmp_ne_flag a sz j t i).symm
  depth := by unfold work; omega
  width := work_width U

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
