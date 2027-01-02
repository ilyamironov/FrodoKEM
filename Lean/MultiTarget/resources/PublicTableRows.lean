import PublicDirectoryWords
import PublicAdaptiveScript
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
set_option maxHeartbeats 120000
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

namespace FromTable
open SynthReader.Selector (loadProgram Phase)
open PublicGen.Series (Key)
variable (table : Key ((PublicGen.ofFamily a sz).q j) → List Bool)
local notation "X" => PublicGen.ofFamily a sz
local notation "T" => PublicGen.Series.bytes a sz j z

/-! Decode all rows of the public stream. The only source of gate
words in these definitions is the table. The lemmas compare each
decoder with its individual public printer. -/

def pair (b : Phase Q) (i : Fin (4*Q)) :
    Option (PrivateCoins.Program p (Register p N) × PrivateCoins.Program p (Register p N)) := do
  let g := SynthReader.cap p N (Packed.Tick.time p W U cap (4*Q) Q)
  let f ← SynthReader.recover p N g (table (.tick b i false))
  let d ← SynthReader.recover p N g (table (.tick b i true))
  return (f.1,d.1)

theorem pair_eq (b : Phase Q) (i : Fin (4*Q)) :
    pair a sz j T b i = PublicGen.Selector.pair a sz j (MatrixOracle.serial true z) (b,i) :=
  rfl

local notation "Y" => PublicGen.Loader.width X j + 1

def rows (i : Fin (SynthReader.Detector.count Q)) := do
  let b ← SynthReader.recover p Y (PublicGen.Prepare.budget a sz j) (table (.prepare i))
  let d ← SynthReader.recover p Y (PublicGen.Address.budget X j) (table (.address i))
  let e ← SynthReader.recover p Y (PublicGen.Decision.budget X j) (table (.decision i))
  return (b.1,d.1,e.1)

theorem rows_eq (i : Fin (SynthReader.Detector.count Q)) :
    rows a sz j T i = PublicGen.Prepare.fetch a sz j z i := by
  unfold FromTable.rows PublicGen.Prepare.fetch PublicGen.Prepare.readRow
    PublicGen.Address.decoded PublicGen.Decision.decoded
  simp only [PublicGen.Series.bytes]
  rw [(@PublicGen.Address.from_packet X hu j z).1,(@PublicGen.Decision.from_packet X hu hc j z).1]
  rfl

local notation "m₀" => WideRead.span p W Q S

def startup :=
  SynthReader.recover p (Wide.span p m₀+1) (SynthReader.cap p (Wide.span p m₀+1) (portWidth p)) (table .start)

theorem startup_eq :
    startup a sz j T = PublicGen.Startup.decoded p m₀ j (MatrixOracle.serial true z) := by
  unfold FromTable.startup
  simp only [PublicGen.Series.bytes]
  rw [PublicGen.Startup.decoded_eq,SynthReader.Batch.correct,
    ← SynthReader.Startup.code_eq p m₀]
  exact (SynthReader.recover_bits (Wide.setPort p m₀) (Nat.succ_pos _)
    (SynthReader.bits_le _ (Wide.prefix_price p m₀ 0).1)).1

end FromTable
end
end Frodo.Security.SeedOnly.UniformGate.Free
