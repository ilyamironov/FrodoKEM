import CollectPassBudget
import CollectCleanup
import FeedScanBudget
import FeedGather
import SpreadPrint
import SpreadCost

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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

open UniformCircuit.Routine.Streaming
open AddressWire.Binary (encode_append)
open private Feed.private_add Feed.shared_add from FeedScanCost

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] {d : ℕ}
    (j : ℕ) (z : Packet p (users j) (caps j))
local notation "In" => packetInput p users caps true
local notation "Q" => a.uniform.time j
local notation "M" => 2*(Q+Q)+2
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

/-- Load all digests, gather all hit flags and fill the selected address. -/
def prepare := Collect.pass a sz j z ++ Feed.gather a sz j z ++ code a sz j

/-- Clear the address while the hit flags are live, then restore the flags
    while the digests are live, and finally clear the digest bank. -/
def unprepare := code a sz j ++ Feed.gather a sz j z ++ Collect.pass a sz j z

def prepareScript : Script In d (fun j z _ => AddressWire.Binary.encode (prepare a sz j z)) :=
  (((Collect.passScript a sz).append (Feed.scanScript a sz)).append (script a sz)).congr (by
    intro j z r _
    simp only [prepare,encode_append])

def unprepareScript : Script In d (fun j z _ => AddressWire.Binary.encode (unprepare a sz j z)) :=
  (((script a sz).append (Feed.scanScript a sz)).append (Collect.passScript a sz)).congr (by
    intro j z r _
    simp only [unprepare,encode_append])

variable {t : ℕ} (coin : Coins p t)

theorem prepare_queries :
    (AddressWire.run (prepare a sz j z)).calls = 2*users j ∧
    (AddressWire.compile coin (prepare a sz j z)).queries = 2*M := by
  obtain ⟨pc,ps⟩ := Collect.pass_queries a sz j z coin
  obtain ⟨gc,gs⟩ := Feed.gather_queries a sz j z coin
  obtain ⟨sc,ss⟩ := no_queries a sz j coin
  rw [prepare,Feed.private_add,Feed.private_add,Feed.shared_add,Feed.shared_add,pc,ps,gc,gs,sc,ss]
  simp

theorem unprepare_queries :
    (AddressWire.run (unprepare a sz j z)).calls = 2*users j ∧
    (AddressWire.compile coin (unprepare a sz j z)).queries = 2*M := by
  obtain ⟨pc,ps⟩ := Collect.pass_queries a sz j z coin
  obtain ⟨gc,gs⟩ := Feed.gather_queries a sz j z coin
  obtain ⟨sc,ss⟩ := no_queries a sz j coin
  rw [unprepare,Feed.private_add,Feed.private_add,Feed.shared_add,Feed.shared_add,pc,ps,gc,gs,sc,ss]
  simp

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
