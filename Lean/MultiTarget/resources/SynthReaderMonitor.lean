import SynthReaderFamily
import SynthMonitor

/-! The startup and test circuits returned by the binary readers are the
ones executed by the synthesized monitor. Its fixed table and the
passive registers are shared without adding table calls. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout QuantumChallengeCell Control.Structural
open QuantumSparseStorage.SlotGates Wire
open BitSparse.Packed (reserveSize)
open Coherent.Synth (Hardware hold dummy)

namespace Monitor
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _


def initCircuit (p : Profile) (w u q k l : ℕ) :
    Option (Shared.Circuit p (Hardware p w u q k l)) :=
  (Startup.read p (WideRead.span p w q (reserveSize p w q k)) l
    (fun _ => Stage.blank p) (dummy p)).map (fun V => .fixed (hold p w u q k l V))

theorem initCircuit_eq (p : Profile) (w u q k l : ℕ) :
    initCircuit p w u q k l = some (Coherent.Synth.initCircuit p w u q k l) := by
  rw [initCircuit,Startup.correct]
  rfl

variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (c : ℕ) [NeZero c] (z : Packet p (users j) c)
    (coin : Coins p t) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "S" => reserveSize p W Q k
local notation "L" => WideRead.Board.reserve p W U c Q
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))

def inspect (i : Fin (Detector.count Q)) :
    Option (Shared.Circuit p (Hardware p W U Q k L)) :=
  (Detector.read W Q S z ops fit i (dummy p) coin).map
    (fun V => .fixed (hold p W U Q k L V))

theorem inspect_eq (i : Fin (Detector.count Q)) :
    inspect a j c z coin k i =
      some (Coherent.Synth.inspect a j c z coin k (Detector.index i)) := by
  rw [inspect,Detector.correct]
  rfl

theorem probe_eq (i : Fin (Q+Q)) :
    inspect a j c z coin k i.castSucc =
      some (Coherent.Synth.inspect a j c z coin k (some i.val)) := by
  rw [inspect_eq,Detector.index,Fin.val_castSucc,ite_eq_left i.isLt]

theorem terminal_eq :
    inspect a j c z coin k (Fin.last (Q+Q)) =
      some (Coherent.Synth.inspect a j c z coin k none) := by
  rw [inspect_eq,Detector.index,Fin.val_last,ite_eq_right (Nat.lt_irrefl _)]

end Monitor

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
