import LowLive
import LowSelectionPrint
import AdaptiveAssemblyBridge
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

/-- These are the eight disjoint operation families that act after
selection. The classification is used in proofs, never by the printer. -/
inductive Kind
  | gate | expand | digest | lanePost | observe | response | saveReply | restore
  deriving DecidableEq

def kind {p : Profile} {w u : ℕ} : Pulse.Output p w u → Option Kind
  | some (.gate _,_) => some .gate
  | some (.expand,_) => some .expand
  | some (.digest,_) => some .digest
  | some (.lanePost,_) => some .lanePost
  | some (.observe _,_) => some .observe
  | some (.response ..,_) => some .response
  | some (.saveReply,_) => some .saveReply
  | some (.restore _,_) => some .restore
  | _ => none

def schedule : List Kind :=
  [.gate,.expand,.digest,.lanePost,.observe,.response,.saveReply,.restore]

theorem once : schedule.Nodup := by decide
theorem complete (r : Kind) : r ∈ schedule := by cases r <;> decide

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

def identityEngine : Engine a sz where
  code _ _ := []
  print := UniformCircuit.Routine.Streaming.Script.fixed []

def sequence (piece : Kind → Engine a sz) : List Kind → Engine a sz
  | [] => identityEngine a sz
  | r :: rs => Route.Completion.assemble a sz (piece r) (sequence piece rs)

/-- Static concatenation, even on a superposition of different operations. -/
def assemble (piece : Kind → Engine a sz) : Engine a sz :=
  Route.Completion.assemble a sz (selectorEngine a sz) (sequence a sz piece schedule)

variable (piece : Kind → Engine a sz) (j : ℕ) (z : Packet p (users j) (caps j))

theorem sequence_code (rs : List Kind) :
    (sequence a sz piece rs).code j z = rs.flatMap (fun r => (piece r).code j z) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [sequence,List.flatMap_cons,← ih]
    rfl

theorem exact_code :
    (assemble a sz piece).code j z =
      selection a sz j z ++ schedule.flatMap (fun r => (piece r).code j z) := by
  rw [← sequence_code]
  rfl

theorem exact_charge (fee : ℕ) :
    AddressWire.charge fee ((assemble a sz piece).code j z) =
      AddressWire.charge fee (selection a sz j z) +
      (schedule.map (fun r => AddressWire.charge fee ((piece r).code j z))).sum := by
  have add (rs : List Kind) :
      AddressWire.charge fee (rs.flatMap fun r => (piece r).code j z) =
        (rs.map (fun r => AddressWire.charge fee ((piece r).code j z))).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.flatMap_cons,AddressWire.charge_append,ih,List.map_cons,List.sum_cons]
  rw [exact_code,AddressWire.charge_append,add]

/-- Selection itself discharges both of its obligations at the original width. -/
theorem executes_of_cells
    (ideal : ∀ i packet h T, Route.OpcodeLive.Cells a sz i packet h T
      (Assembly.gate h T (AddressWire.run (Route.lift a sz i
        ((sequence a sz piece schedule).code i packet)))))
    (physical : ∀ i packet {t} (c : Coins p t) T,
      Route.OpcodeLive.Cells a sz i packet (PrivateCoins.eval c) T
        ((AddressWire.compile c (Route.lift a sz i
          ((sequence a sz piece schedule).code i packet))).run T)) :
    Machine.ExecutesBody a sz (assemble a sz piece) :=
  Route.Completion.executesBody a sz _ _ (fun i packet h T => ideal_correct a sz i packet h T)
    ideal (fun i packet _ c T => seeded_correct a sz i packet T c) physical

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
