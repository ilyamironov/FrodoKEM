import PublicTableScript
import PublicDirectoryRead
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
/-- The single finite transducer supplies all variable reader blocks. -/
def run : Assembly.Script p Z :=
  FromTable.run a sz j z (Series.table a sz j (MatrixOracle.serial true z))

theorem run_eq : run a sz j z = executable a j cap z := by
  rw [run, Series.table_eq, FromTable.run_eq, Generated.run_eq]

def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) : Assembly.Script p Z :=
  run a sz j (data,MatrixOracle.registered A data.keys)

theorem build_eq : build a sz j = builder a j cap := by
  funext A data
  exact run_eq a sz j _

theorem corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz j) := by
  rw [build_eq]
  exact Free.corresponds a j cap base

local notation "priv" => ticks*(4*U+10)+(8*Q+2)*(2*U+2)
local notation "M" => Assembly.Script.compile (run a sz j z) (Q+Q)

theorem exact_calls : (M).program.calls = priv := by
  rw [run_eq]
  exact Free.exact_calls a j cap z

theorem exact_queries (h : Tape p) :
    ((M).program.lower h).queries = ticks*(16*Q+10) := by
  rw [run_eq]
  exact Free.exact_queries a j cap z h

def emitted (A : MatrixOracle.Oracle p) := Assembly.emit (build a sz j A) (Q+Q)

theorem short_eq {X : Type} [Fintype X] (μ : GHS25.Selector.Shift.Law X)
    (base : X → Ietf.Primitives) :
    shortJoint μ base (fun x => emitted a sz j (ofBase p (base x))) priv =
      publicJointCPA μ base (fun _ => a.strategy j) cap Q Q Q (fun _ => a.fit j) := by
  simp only [emitted,build_eq]
  exact Free.short_eq a j cap μ base
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
