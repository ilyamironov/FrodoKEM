import PublicCompactCost
import PublicOpcodeSize
import PackedShadowNumbers
import PublicGen
import FreeScriptIndexed
import FreeBody
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact
open PublicGen
/-- The resource model includes the finite control even for a zero-tick run. -/
theorem state_floor (i : ℕ) (r : ℕ → ℕ) : 2^Source.latchWidth p + 2 ≤ space a sz r i := by
  have h : 2^Source.latchWidth p + 2 ≤
      (Series.printer a sz).space i (Loader.input (ofFamily a sz) i) :=
    (Nat.succ_le_succ (OpcodeSize.printer a sz)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  unfold space readingSpace Series.totalSpace
  exact h.trans (by omega)

def exponents (g : KEM.Generator) :=
  (Source.latchWidth (Shadow.standard .l640 g),Source.latchWidth (Shadow.standard .l976 g),
    Source.latchWidth (Shadow.standard .l1344 g))

theorem standard_exponents (g : KEM.Generator) : exponents g = (78016,126336,173568) := by
  cases g <;> decide

theorem standard640 (g : KEM.Generator) (a : Source.Family (Shadow.standard .l640 g) users widths)
    (i : ℕ) (r : ℕ → ℕ) : 2^78016 + 2 ≤ space a sz r i := by
  have e := congrArg Prod.fst (standard_exponents g)
  change Source.latchWidth (Shadow.standard .l640 g) = 78016 at e
  rw [← e]
  exact state_floor a sz i r
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
