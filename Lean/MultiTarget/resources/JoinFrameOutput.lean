import JoinFramePrint
import JoinFrameBinary
import JointVerified
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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
set_option maxHeartbeats 95000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Frame
open UniformCircuit.Routine.Streaming
open AddressWire.Binary.Framing (Symbol)
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "D" => placeWidth a sz j
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
local notation "Q" => a.uniform.time j
local notation "U" => users j

attribute [local irreducible] script Join.script
def suffixBits := header ++ AddressWire.Binary.encode flat
def bitsOut := (word a sz j z).flatMap AddressWire.Binary.Framing.bits ++ suffixBits a sz j z

/-- A single binary machine. The framed part contains every selector
and detector, followed by one reusable copy of the body description. -/
def printer : Uniform In (bitsOut a sz) :=
  combine (input:=In) (xs:=fun i x => Frame.word a sz i x) (ys:=suffixBits a sz) (script a sz) (Join.script a sz)

local notation "m₀" => printer a sz
def clock := elapsed m₀ j
def memory := MarkPrint.memory j (packetLength p sz j) (clock a sz j) + (m₀).time j

theorem time_eq :
    (m₀).time j = ((script a sz).time j 0 + (Join.script a sz (d:=0)).time j 0)*4 :=
  combine_time (input:=In) (xs:=fun i x => Frame.word a sz i x) (ys:=suffixBits a sz) (script a sz) (Join.script a sz) j

attribute [local irreducible] printer

theorem print_poly :
    Poly (m₀).time ∧ Poly (clock a sz) ∧ Poly (memory a sz) := by
  have clk : Poly (clock a sz) := (Poly.const (m₀).machine.states).add (m₀).polynomial
  exact ⟨(m₀).polynomial,clk,(memory_poly sz p clk).add (m₀).polynomial⟩

theorem printed :
    let sim := (m₀).machine.run j (In j z)
    let cfg := sim ((m₀).time j)
    cfg.state = none ∧ cfg.output = bitsOut a sz j z ∧ cfg.output.length ≤ (m₀).time j ∧
    ∀ k ≤ (m₀).time j, (sim k).space + cfg.output.length ≤ memory a sz j := by
  have cap := measured m₀ j z
  have len : (In j z).length = packetLength p sz j := MatrixOracle.serial_exact true z
  unfold reserve at cap
  rw [len] at cap
  exact cap

end Frame


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
