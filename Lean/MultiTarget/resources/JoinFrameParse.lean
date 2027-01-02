import JoinFrame
import JoinFrameListParse

/-! Read a complete panel from the front of a bit stream. The count q
determines the number of probe rows and the length of every phase.
The trailing instruction stream is returned verbatim. -/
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
open AddressWire.Binary.Framing (Symbol payloadWord bits literals)
open AddressWire.Binary (readBlock readNat readBlock_frame readNat_ok)

variable {p : Profile} {w : ℕ}


def readPair (p : Profile) (w : ℕ) (raw : List Bool) : Option (Pair p w × List Bool) := do
  let (before,r) ← readBlock p w raw
  let (after,r) ← readBlock p w r
  return ((before,after),r)

def readPhase (p : Profile) (w n : ℕ) := readMany (readPair p w) n

def readProbe (p : Profile) (w n : ℕ) (raw : List Bool) : Option (Probe p w × List Bool) := do
  let (pre,r) ← readPhase p w n raw
  let (test,r) ← readBlock p w r
  let (post,r) ← readPhase p w n r
  return ((pre,test,post),r)

def read (p : Profile) (w : ℕ) (raw : List Bool) : Option (Panel p w × List Bool) := do
  let (q,r) ← readNat raw
  let (k,r) ← readNat r
  if h : k < w+1 then
    let (start,r) ← readBlock p w r
    let (boot,r) ← readPhase p w (4*q) r
    let (rows,r) ← readMany (readProbe p w (4*q)) (q+q) r
    let (lastBlock,r) ← readBlock p w r
    return (⟨start,boot,rows,lastBlock,⟨k,h⟩⟩,r)
  else none

theorem block_bits (x : Block p w) : (payloadWord (AddressWire.Binary.encode x)).flatMap bits = AddressWire.Binary.frame x :=
  AddressWire.Binary.Framing.payload_ok _

theorem readPair_ok (x : Pair p w) (r : List Bool) :
    readPair p w ((pairWord x).flatMap bits ++ r) = some (x,r) := by
  simp [pairWord,List.flatMap_append,block_bits,List.append_assoc,readPair]

theorem readPhase_ok {n : ℕ} (xs : Fin n → Pair p w) (r : List Bool) :
    readPhase p w n ((phaseWord (List.ofFn xs)).flatMap bits ++ r) = some (List.ofFn xs,r) :=
  readMany_ok (readPair p w) n xs pairWord (fun i => readPair_ok (xs i)) r

theorem readProbe_ok {n : ℕ} (xs ys : Fin n → Pair p w) (test : Block p w) (r : List Bool) :
    let v := (List.ofFn xs,test,List.ofFn ys)
    readProbe p w n ((rowWord v).flatMap bits ++ r) = some (v,r) := by
  simp [rowWord,List.flatMap_append,block_bits,List.append_assoc,readProbe,readPhase_ok]


variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    (j : ℕ) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "D" => placeWidth a sz j
local notation "Q" => a.uniform.time j
attribute [local irreducible] placeWidth

theorem readRows_ok (r : List Bool) :
    readMany (readProbe p D (4*Q)) (Q+Q)
      (((panel a sz j z).probes.flatMap rowWord).flatMap bits ++ r) =
      some ((panel a sz j z).probes,r) := by
  refine readMany_ok (readProbe p D (4*Q)) (Q+Q) (fun i => row a sz j z i.val) rowWord ?_ r
  intro i tail
  unfold row phase
  exact readProbe_ok _ _ _ tail

theorem read_ok (r : List Bool) :
    read p D ((word a sz j z).flatMap bits ++ r) = some (panel a sz j z,r) := by
  have boot (s : List Bool) :
      readPhase p D (4*Q) ((phaseWord (panel a sz j z).boot).flatMap bits ++ s) =
        some ((panel a sz j z).boot,s) := by
    dsimp only [panel,phase]
    exact readPhase_ok _ _
  have lamp := (panel a sz j z).lamp.isLt
  simp only [word,List.flatMap_append,literals,block_bits,List.append_assoc,read,
    readNat_ok,Option.bind_eq_bind,Option.bind_some,dite_eq_left lamp,
    readBlock_frame,boot,readRows_ok]
  rfl

end Frame

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
