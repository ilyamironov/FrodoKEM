import ReserveSchedule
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
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Frame
open AddressWire.Factory (Block)
open AddressWire.Binary.Framing (Symbol payloadWord)
open AddressWire.Binary (natBits)

variable {p : Profile} {w : ℕ}

abbrev Pair (p : Profile) (w : ℕ) := Block p w × Block p w
abbrev Phase (p : Profile) (w : ℕ) := List (Pair p w)
abbrev Probe (p : Profile) (w : ℕ) := Phase p w × Block p w × Phase p w
structure Panel (p : Profile) (w : ℕ) where
  init : Block p w
  boot : Phase p w
  probes : List (Probe p w)
  tail : Block p w
  lamp : Fin (w+1)

def pairWord (x : Pair p w) := payloadWord (AddressWire.Binary.encode x.1) ++ payloadWord (AddressWire.Binary.encode x.2)
def phaseWord (x : Phase p w) := x.flatMap pairWord
def rowWord (x : Probe p w) :=
  phaseWord x.1 ++ payloadWord (AddressWire.Binary.encode x.2.1) ++ phaseWord x.2.2

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    (j : ℕ) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "D" => placeWidth a sz j
local notation "Q" => a.uniform.time j
attribute [local irreducible] placeWidth

def pair (r : List ℕ) : Pair p D :=
  (Select.routed a sz j z r false,Select.routed a sz j z r true)

def phase (m pos : ℕ) : Phase p D :=
  List.ofFn fun i : Fin (4*Q) => pair a sz j z [i.val,pos,m]

def row (i : ℕ) : Probe p D :=
  (phase a sz j z 1 i,Detector.code a sz j z (some i),phase a sz j z 2 i)

def panel : Panel p D where
  init := Routing.init a sz j
  boot := phase a sz j z 0 0
  probes := List.ofFn fun i : Fin (Q+Q) => row a sz j z i.val
  tail := Detector.code a sz j z none
  lamp := indicator a sz j

def word : List Symbol :=
  let x := panel a sz j z
  (natBits Q).map Sum.inr ++ (natBits x.lamp.val).map Sum.inr ++
    payloadWord (AddressWire.Binary.encode x.init) ++ phaseWord x.boot ++
    x.probes.flatMap rowWord ++ payloadWord (AddressWire.Binary.encode x.tail)

end Frame


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
