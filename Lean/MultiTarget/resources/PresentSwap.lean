import PresentPacket
import PresentWires
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "board" => Port p × Bank p U × P
local notation "E" => label a sz j z
attribute [local irreducible] placeWidth

open Figure5LimitedEncoding (bits)

/-- The masked encoding transports the semantic address swap to a swap
    of zero and the packet-derived delta, including coincident endpoints. -/
theorem swap_addr (i : Fin U) (x : board) :
    (fun k => (E (SelectScan.present a j z i x)).2.2 (addr a sz j k)) =
      Equiv.swap (fun _ => false : Bits (bits p)) (delta z i)
        (fun k => (E x).2.2 (addr a sz j k)) := by
  let f : Figure5QuantumCPA.Addr p → Bits (bits p) :=
    fun v k => privateAddr p v k ^^ privateAddr p (clear p).1 k
  have inj : Function.Injective f := by
    intro v w e
    apply (privateAddr p).injective
    funext k
    have h := congrArg (fun b => b ^^ privateAddr p (clear p).1 k) (congrFun e k)
    simpa only [f,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using h
  have zero : f (clear p).1 = fun _ => false := by
    funext k
    exact Bool.xor_self _
  have h := inj.map_swap (clear p).1 (.inl (z.1.keys i)) x.1.1
  rw [zero] at h
  simp only [read_addr]
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
