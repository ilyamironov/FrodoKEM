import MonitorLegacyCounter
import SlimPrice

/-! The state table and time of the actual source-length counter used
by the initial rows, the layer loop, and both adaptive transition readers.
These two bounds apply even when the profile varies. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Slim
open UniformCircuit.Routine.Streaming
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
local notation "In" => PacketBits p U C
local notation "S" => a.uniform.machine.states

theorem opcode_states (d : ℕ) :
    ((fetch a sz (Layers.opcodeIndex (d:=d))).program (α:=Bool)).states ≤
      Read.fetchStates sz.users.machine.states (8*p.pkBytes) S (9*S)
        ((LengthMeter.index d).program (α:=Bool)).states :=
  fetch_states a sz (Layers.opcodeIndex (d:=d))

theorem opcode_time (d n R : ℕ) :
    (fetch a sz (Layers.opcodeIndex (d:=d))).time n R ≤
      LengthMeter.replayTime (8*p.pkBytes) n (sz.users.time n) (U n) (a.uniform.time n)
        S R ((LengthMeter.index d).time 0 R) :=
  price_power a sz (Layers.opcodeIndex (d:=d)) n R

theorem count_states (d : ℕ) :
    ((count a sz d).program (α:=Bool)).states ≤
      LengthMeter.table d a.boundGen.machine.states sz.users.machine.states (8*p.pkBytes) S :=
  LengthMeter.table_bound
    (Counter.unary (input:=In) (d:=d) a.boundGen 1)
    (fetch a sz (Counter.reg ⟨1,by omega⟩))
    (Box.findSize_le a.boundGen.machine 1)
    (fetch_states a sz (Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩)) (alternatives a)

theorem count_time (d n R : ℕ) :
    (count a sz d).time n R ≤
      LengthMeter.time d (8*p.pkBytes) n (a.boundGen.time n) (sz.users.time n) (U n)
        (a.uniform.time n) S R :=
  LengthMeter.time_bound
    (Counter.unary (input:=In) (d:=d) a.boundGen 1)
    (fetch a sz (Counter.reg ⟨1,by omega⟩)) rfl
    (fun Z => price_power a sz (Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩) n Z)

theorem remaining_states (d : ℕ) :
    ((remaining a sz d).program (α:=Bool)).states ≤
      LengthMeter.suffixTable d (LengthMeter.table (d+2) a.boundGen.machine.states
        sz.users.machine.states (8*p.pkBytes) S) :=
  LengthMeter.suffix_table (count a sz (d+2)) (count_states a sz (d+2))

theorem remaining_time (d n R : ℕ) :
    (remaining a sz d).time n R ≤
      LengthMeter.suffixTime d R (LengthMeter.time (d+2) (8*p.pkBytes) n (a.boundGen.time n)
        (sz.users.time n) (U n) (a.uniform.time n) S) :=
  LengthMeter.suffix_time (count a sz (d+2)) n R (count_time a sz (d+2) n)

section Varying
variable {P : ℕ → Profile} {N R : ℕ → ℕ} {users work caps : ℕ → ℕ → ℕ}
  (src : ∀ i, Source.Family (P i) (users i) (work i))
  (sizes : ∀ i, Sizes (users i) (caps i))

/-- The source table and the two unary generators may all vary.
The size of the ambient opcode type does not occur as an input cost. -/
theorem opcode_poly (d : ℕ) (hp : Poly fun i => 8*(P i).pkBytes)
    (hb : Good N (fun i => (src i).boundGen))
    (hu : Good N (fun i => (sizes i).users))
    (hs : Poly fun i => (src i).uniform.machine.states) (hr : Poly R) :
    let reader := fun i => fetch (src i) (sizes i) (Layers.opcodeIndex (d:=d))
    (Poly fun i => ((reader i).program (α:=Bool)).states) ∧
    (Poly fun i => (reader i).time (N i) (R i)) :=
  ⟨(Read.slimStates_poly hu.control hp hs
      (Poly.const ((LengthMeter.index d).program (α:=Bool)).states)).of_le
      (fun i => opcode_states (src i) (sizes i) d),
    (LengthMeter.replay_poly hp hb.index hu.clock hu.value hb.value hs hr
      ((LengthMeter.index d).poly hr)).of_le (fun i => opcode_time (src i) (sizes i) d (N i) (R i))⟩

theorem count_poly (d : ℕ) (hp : Poly fun i => 8*(P i).pkBytes)
    (hb : Good N (fun i => (src i).boundGen))
    (hu : Good N (fun i => (sizes i).users))
    (hs : Poly fun i => (src i).uniform.machine.states) (hr : Poly R) :
    (Poly fun i => ((count (src i) (sizes i) d).program (α:=Bool)).states) ∧
    (Poly fun i => (count (src i) (sizes i) d).time (N i) (R i)) :=
  ⟨(LengthMeter.table_poly d hb.control hu.control hp hs).of_le
      (fun i => count_states (src i) (sizes i) d),
    (LengthMeter.time_poly (Poly.const d) hp hb.index hb.clock hu.clock hu.value hb.value hs hr).of_le
      (fun i => count_time (src i) (sizes i) d (N i) (R i))⟩

theorem remaining_poly (d : ℕ) (hp : Poly fun i => 8*(P i).pkBytes)
    (hb : Good N (fun i => (src i).boundGen))
    (hu : Good N (fun i => (sizes i).users))
    (hs : Poly fun i => (src i).uniform.machine.states) (hr : Poly R) :
    (Poly fun i => ((remaining (src i) (sizes i) d).program (α:=Bool)).states) ∧
    (Poly fun i => (remaining (src i) (sizes i) d).time (N i) (R i)) := by
  have tbl := LengthMeter.table_poly (d+2) hb.control hu.control hp hs
  let c := fun i => LengthMeter.time (d+2) (8*(P i).pkBytes) (N i)
    ((src i).boundGen.time (N i)) ((sizes i).users.time (N i))
    (users i (N i)) ((src i).uniform.time (N i)) (src i).uniform.machine.states
  have dur := LengthMeter.suffix_time_poly d (c:=c)
    (fun {_} hz => LengthMeter.time_poly (Poly.const (d+2)) hp hb.index hb.clock hu.clock
      hu.value hb.value hs hz) hr
  exact ⟨(LengthMeter.suffix_table_poly d tbl).of_le
      (fun i => remaining_states (src i) (sizes i) d),
    dur.of_le (fun i => remaining_time (src i) (sizes i) d (N i) (R i))⟩

end Varying
end Slim
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
